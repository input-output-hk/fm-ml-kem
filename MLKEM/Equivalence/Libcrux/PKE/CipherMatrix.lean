import MLKEM.Equivalence.Libcrux.PKE.CipherDot

/-! The transposed matrix is already in destination order. Each
completed row is transformed back and combined with its error. -/

namespace MLKEM.Equivalence.Libcrux.Cipher
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Matrix (K rankEq atIdx Mat)
open Product (Vec)
variable [Params]

open Product (Work SliceIt beginIter iterator)
open KeyGeneration (emptyRings)

theorem unchanged (x : Vec) (i : Usize) (hi : i.val < K.val)
    (h : atIdx x ⟨i.val,hi⟩ = zeroRE) : x.set i zeroRE = x := by
  apply Aeneas.Std.Array.ext
  rw [Array.set_val_eq]
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_set]
  split
  · subst j
    exact h.symm
  · rfl

def nextRow (x y : Vec) (i : Usize) (a : Vec) (r : Enum (SliceIt Vec)) (v : Work) :
    Result (EnumFlow (SliceIt Vec) Work) := do
  let (t, p) ← matrix.compute_vector_u_loop0_loop0 ops (beginIter a) x v.1 v.2 i
  let (s, back) ← Array.index_mut_usize t i
  let u ← invert_ntt.invert_ntt_montgomery K ops s
  let (s', back') ← Array.index_mut_usize (back u) i
  let e ← Array.index_usize y i
  let w ← polynomial.PolynomialRingElement.add_error_reduce ops s' e
  .ok (.cont (r, back' w, p))

def Done (v : PolyVec) (i : Nat) (t : Work) : Prop :=
  ∀ j : Fin K.val, if j.val < i then
    Binomial.Centered 1664 (v[j.val]'(by rw [← rankEq]; exact j.isLt)) (atIdx t.1 j)
    else atIdx t.1 j = zeroRE

theorem rows (m : PolyMat) (a : Mat K) (s e : PolyVec) (x y : Vec)
    (ha : Matrix.Represents m a) (hx : Noise.VecRep (Binomial.Centered 1664) s x)
    (hy : Noise.VecRep (Binomial.Centered 2) e y) :
    matrix.compute_vector_u_loop0 ops (beginIter a) x y emptyRings zeroRE
      ⦃ r => Done (vecAdd (invnttv (nttMmul m s)) e) K.val r ⦄ := by
  have eq : (fun (u, t, p) => matrix.compute_vector_u_loop0.body ops x y u t p) =
      each (iterator Vec) (nextRow x y) := by
    funext ⟨u,t,p⟩
    unfold matrix.compute_vector_u_loop0.body each
    dsimp only
    congr 1
    funext ⟨o,r⟩
    rcases o with _ | ⟨i,z⟩
    · rfl
    simp only [uncurry_apply_pair, lift, core.slice.Slice.iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
    rfl
  unfold matrix.compute_vector_u_loop0
  rw [eq]
  refine Product.overArray a (Done (vecAdd (invnttv (nttMmul m s)) e)) _ ?_ (nextRow x y) ?_
  · intro j
    rw [if_neg (by omega)]
    exact Matrix.atRepeat zeroRE j
  rintro i hi r ⟨t,p⟩ H
  have le : i.val < kvec := by rwa [← rankEq]
  have row : Noise.VecRep Matrix.Rep m[i.val] (atIdx a ⟨i.val,hi⟩) := by
    intro j
    exact ha ⟨i.val,le⟩ (j.cast rankEq)
  have old := H ⟨i.val,hi⟩
  rw [if_neg (by simp)] at old
  have run := Product.dotLoop m[i.val] s _ x t row hx i hi p
  rw [unchanged t i hi old] at run
  have same : matrix.compute_vector_u_loop0_loop0 ops (beginIter (atIdx a ⟨i.val,hi⟩)) x t p i =
      matrix.compute_As_plus_e_loop0_loop0 ops (beginIter (atIdx a ⟨i.val,hi⟩)) t x p i := rfl
  simp only [nextRow, same]
  step with run as ⟨t',p',acc⟩
  obtain ⟨cur,rest⟩ := acc
  rw [Product.dotEnd] at cur
  simp only [Matrix.mutAt t' i hi, bind_ok]
  step with Inverse.transform K _ _ (limit cur) as ⟨u,hu⟩
  simp only [Matrix.mutAt (t'.set i u) i hi, Matrix.atSet, if_true, Matrix.readAt y i hi, bind_ok]
  step with Inverse.addError hu (hy ⟨i.val,hi⟩) as ⟨w,hw⟩
  refine ⟨_,rfl,?_⟩
  intro j
  by_cases same : j.val = i.val
  · have eqj : j = ⟨i.val,hi⟩ := Fin.ext same
    subst j
    simp only [Matrix.atSet, if_true, vecAdd, invnttv, nttMmul, Vector.getElem_zipWith, Vector.getElem_map]
    rw [if_pos (by omega)]
    exact hw
  · simp only [Matrix.atSet, if_neg same, rest j same,
      show j.val < i.val+1 ↔ j.val < i.val by omega]
    exact H j

theorem first (m : PolyMat) (a : Mat K) (s e : PolyVec) (x y : Vec)
    (ha : Matrix.Represents m a) (hx : Noise.VecRep (Binomial.Centered 1664) s x)
    (hy : Noise.VecRep (Binomial.Centered 2) e y) :
    matrix.compute_vector_u ops a x y
      ⦃ r => Noise.VecRep (Binomial.Centered 1664) (vecAdd (invnttv (nttMmul m s)) e) r ⦄ := by
  have init : core.array.from_fn K
      (matrix.compute_vector_u.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement
        K ops) () = .ok emptyRings := KeyGeneration.initError
  unfold matrix.compute_vector_u
  rw [init, bind_ok, Portable.zero, bind_ok]
  simp only [lift, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  obtain ⟨⟨t,p⟩, run, ht⟩ := spec_imp_exists (rows m a s e x y ha hx hy)
  unfold beginIter at run
  rw [run, bind_ok, uncurry_apply_pair]
  obtain ⟨clean, eq⟩ := KeyGeneration.wipePoly p
  change polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize.zeroize ops p = .ok clean at eq
  rw [eq, bind_ok, spec_ok]
  intro j
  have v := ht j
  rwa [if_pos j.isLt] at v

end MLKEM.Equivalence.Libcrux.Cipher
