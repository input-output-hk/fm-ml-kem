import MLKEM.Equivalence.Libcrux.NTT.Products.DotLoop
import MLKEM.Equivalence.Libcrux.NTT.Forward.Transform

/-! Complete portable key generation. Each row accumulates at most four
products, restores standard residues and adds the sampled error. -/

namespace MLKEM.Equivalence.Libcrux.Product
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Transform

open Matrix (Arr K rankEq atIdx Mat)
variable [Params]

abbrev Vec := KeyGeneration.Rings

def nextRow (x y : Vec) (i : Usize) (a : Vec) (r : Enum (SliceIt Vec)) (v : Work) :
    Result (EnumFlow (SliceIt Vec) Work) := do
  let t ← Array.update v.1 i zeroRE
  let (t', p) ← matrix.compute_As_plus_e_loop0_loop0 ops (beginIter a) t x v.2 i
  let (s, back) ← Array.index_mut_usize t' i
  let e ← Array.index_usize y i
  let u ← polynomial.PolynomialRingElement.add_standard_error_reduce ops s e
  .ok (.cont (r, back u, p))

def Done (v : PolyVec) (i : Nat) (t : Work) : Prop :=
  ∀ j : Fin K.val, j.val < i →
    Binomial.Centered 1664 (v[j.val]'(by rw [← rankEq]; exact j.isLt)) (atIdx t.1 j)

theorem computeRows (m : PolyMat) (a : Mat K) (s e : PolyVec) (x y init : Vec)
    (ha : Matrix.Represents m a) (hx : Noise.VecRep (Binomial.Centered 1664) s x)
    (hy : Noise.VecRep (Binomial.Centered 1664) e y) :
    matrix.compute_As_plus_e_loop0 ops zeroRE (beginIter a) init x y zeroRE
      ⦃ r => Done (vecAdd (nttMmul m s) e) K.val r ⦄ := by
  have eq : (fun (u, t, p) => matrix.compute_As_plus_e_loop0.body ops zeroRE x y u t p) =
      each (iterator Vec) (nextRow x y) := by
    funext ⟨u,t,p⟩
    unfold matrix.compute_As_plus_e_loop0.body each
    dsimp only
    congr 1
    funext ⟨o,r⟩
    rcases o with _ | ⟨i,z⟩
    · rfl
    simp only [uncurry_apply_pair, lift, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
    rfl
  unfold matrix.compute_As_plus_e_loop0
  rw [eq]
  refine overArray a (Done (vecAdd (nttMmul m s) e)) _ (by intro j hj; omega) (nextRow x y) ?_
  rintro i hi r ⟨t,p⟩ h
  have le : i.val < kvec := by rwa [← rankEq]
  have row : Noise.VecRep Matrix.Rep m[i.val] (atIdx a ⟨i.val,hi⟩) := by
    intro j
    exact ha ⟨i.val,le⟩ (j.cast rankEq)
  simp only [nextRow, Matrix.updateAt t i hi zeroRE, bind_ok]
  step with dotLoop m[i.val] s _ x t row hx i hi p as ⟨t',p',acc⟩
  obtain ⟨cur,rest⟩ := acc
  rw [dotEnd] at cur
  simp only [Matrix.mutAt t' i hi, Matrix.readAt y i hi, bind_ok]
  step with addError cur (hy ⟨i.val,hi⟩) as ⟨u,hu⟩
  refine ⟨_,rfl,?_⟩
  intro j hj
  by_cases same : j.val = i.val
  · have eqj : j = ⟨i.val,hi⟩ := Fin.ext same
    subst j
    simp only [Matrix.atSet, vecAdd, nttMmul, Vector.getElem_zipWith, Vector.getElem_map]
    exact hu
  · rw [Matrix.atSet, if_neg same, rest j same]
    exact h j (by omega)

theorem compute : Transform.ProductSpec := by
  intro m a s x e y ha hx hy
  obtain ⟨⟨t,p⟩, eq, done⟩ := spec_imp_exists (computeRows m a s e x y KeyGeneration.emptyRings ha hx hy)
  obtain ⟨v,hv⟩ := KeyGeneration.wipePoly p
  change polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize.zeroize ops p = .ok v at hv
  refine ⟨t, ?_, fun j => Reduction.serializable (done j j.isLt)⟩
  simp only [matrix.compute_As_plus_e, Portable.zero, lift, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  unfold beginIter at eq
  rw [eq, bind_ok, uncurry_apply_pair, hv, bind_ok]

theorem pkeKeygen [Keccak] : KeyGeneration.PkeKeygen :=
  KeyGeneration.fromSteps (Noise.vector Binomial.cbd Transform.forward) compute
    (KeyGeneration.canSerialize (fun _ _ h j => Reduction.serializable (h j)) (fun _ _ h => h))

omit [Params] in
theorem rustKeygen [p : Params] [Keccak] (h : HashAgreement) (d z : Seed) :
    (portable p).keygen (packCoins d z) =
      rustResult (portable p).packPair (Models.Functional.keygen d z) :=
  KeyGeneration.wrapper pkeKeygen h d z

theorem keygen [Keccak] : Keygen := keygenFromPKE pkeKeygen

omit [Params] in
theorem sufficesForAll (enc : ∀ [Params] [Keccak], Encryption.CoreSpec)
    (dec : ∀ [Params], Decapsulation.UnpackedSpec) : AllVariants :=
  Transform.sufficesForAll (fun {_} => compute) enc dec

end MLKEM.Equivalence.Libcrux.Product
