import MLKEM.Equivalence.Libcrux.NTT.Products.DotProduct

/-! The inner loop of compute_As_plus_e uses the destination slot
for the running dot product. Every other slot is unchanged. -/

namespace MLKEM.Equivalence.Libcrux.Product
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Transform

open Matrix (Arr K rankEq atIdx)

variable [Params]

abbrev Work := KeyGeneration.Rings × RE

def addTerm (x : KeyGeneration.Rings) (i j : Usize) (a : RE)
    (r : Enum (SliceIt RE)) (v : Work) : Result (EnumFlow (SliceIt RE) Work) := do
  let b ← Array.index_usize x j
  let p ← polynomial.PolynomialRingElement.ntt_multiply ops a b
  let (s, back) ← Array.index_mut_usize v.1 i
  let t ← polynomial.PolynomialRingElement.add_to_ring_element K ops s p
  .ok (.cont (r, back t, p))

def Acc (a b : PolyVec) (init : KeyGeneration.Rings) (i : Fin K.val) (j : Nat) (v : Work) :=
  Binomial.Centered (j*2200) (scalePoly (dot a b j)) (atIdx v.1 i) ∧
  ∀ l : Fin K.val, l.val ≠ i.val → atIdx v.1 l = atIdx init l

theorem dotLoop (a b : PolyVec) (row x init : KeyGeneration.Rings)
    (ha : Noise.VecRep Matrix.Rep a row) (hb : Noise.VecRep (Binomial.Centered 1664) b x)
    (i : Usize) (hi : i.val < K.val) (scratch : RE) :
    matrix.compute_As_plus_e_loop0_loop0 ops (beginIter row) (init.set i zeroRE) x scratch i
      ⦃ r => Acc a b init ⟨i.val,hi⟩ K.val r ⦄ := by
  have eq : (fun (u, t, p) => matrix.compute_As_plus_e_loop0_loop0.body ops x i u t p) =
      each (iterator RE) (addTerm x i) := by
    funext ⟨u,t,p⟩
    unfold matrix.compute_As_plus_e_loop0_loop0.body each
    dsimp only
    congr 1
    funext ⟨o,r⟩
    rcases o with _ | ⟨j,z⟩ <;> rfl
  unfold matrix.compute_As_plus_e_loop0_loop0
  rw [eq]
  refine overArray row (Acc a b init ⟨i.val,hi⟩) _ ?_ (addTerm x i) ?_
  · constructor
    · simp only [Matrix.atSet]
      exact zero a b
    · intro l hl
      rw [Matrix.atSet, if_neg hl]
  · rintro j hj r ⟨t,p⟩ ⟨cur,rest⟩
    have le : j.val < kvec := by rwa [← rankEq]
    have up := rank
    simp only [addTerm, Matrix.readAt x j hj, Matrix.mutAt t i hi, bind_tc_ok]
    step with product (canonical (ha ⟨j.val,hj⟩)) (hb ⟨j.val,hj⟩) (by decide) as ⟨u,hu⟩
    step with add K cur hu (by omega) as ⟨v,hv⟩
    refine ⟨_,rfl,?_,?_⟩
    · simp only [Matrix.atSet, dotNext a b _ le, Nat.succ_mul]
      rw [scaleAdd] at hv
      exact hv
    · intro l hl
      rw [Matrix.atSet, if_neg hl]
      exact rest l hl

end MLKEM.Equivalence.Libcrux.Product
