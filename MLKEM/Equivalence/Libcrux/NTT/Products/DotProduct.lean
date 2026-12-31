import MLKEM.Equivalence.Libcrux.NTT.Products.Accumulate

/-! Rust accumulates products from left to right. The model folds
the list from the right. Track the fold of each completed prefix. -/

namespace MLKEM.Equivalence.Libcrux.Product
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Transform

open Matrix (Arr K rankEq atIdx)

theorem scaleAdd (f g : Poly) :
    polyAdd (scalePoly f) (scalePoly g) = scalePoly (polyAdd f g) := by
  apply Vector.ext
  intro i hi
  simp only [scalePoly, polyAdd, Vector.getElem_zipWith, Vector.getElem_map, scaled, add_mul]

theorem sumAppend (l : List Poly) (f : Poly) :
    (l ++ [f]).foldr polyAdd zeroPoly = polyAdd (l.foldr polyAdd zeroPoly) f := by
  induction l with
  | nil =>
    apply Vector.ext
    intro i hi
    simp [polyAdd, zeroPoly]
  | cons a l ih =>
    rw [List.cons_append, List.foldr_cons, ih, List.foldr_cons]
    apply Vector.ext
    intro i hi
    simp [polyAdd, add_assoc]

variable [Params]

def dot (a b : PolyVec) (j : Nat) : Poly :=
  ((Vector.zipWith basemul a b).toList.take j).foldr polyAdd zeroPoly

theorem dotNext (a b : PolyVec) (j : Nat) (hj : j < kvec) :
    dot a b (j+1) = polyAdd (dot a b j) (basemul a[j] b[j]) := by
  unfold dot
  rw [List.take_succ_eq_append_getElem (by simpa using hj), sumAppend]
  simp

theorem dotEnd (a b : PolyVec) : dot a b K.val = nttDotp a b := by
  unfold dot nttDotp
  rw [rankEq, List.take_of_length_le (by simp)]

theorem zero (a b : PolyVec) : Binomial.Centered 0 (scalePoly (dot a b 0)) zeroRE := by
  intro j hj le i hi
  have z : zeroRE.coefficients.val[j].elements.val[i]! = 0#i16 := by
    simp only [zeroRE, Array.repeat_val, List.getElem_replicate]
    rw [getElem!_pos _ _ (by rw [List.length_replicate]; exact hi), List.getElem_replicate]
  rw [z, readScale _ _ (by omega), Packing.getD _ _ (by omega)]
  simp [dot, zeroPoly, scaled]

omit [Params] in
theorem canonical {f : Poly} {x : RE} (h : Matrix.Rep f x) : Binomial.Centered 3328 f x := by
  intro j hj le i hi
  have e := h j hj le i hi
  have lt : (f.getD (j*16+i) 0).val < 3329 := ZMod.val_lt _
  rw [e]
  exact ⟨by omega, by omega, by simp⟩

abbrev SliceIt (T : Type) := core.slice.iter.Iter T
abbrev iterator (T : Type) := core.iter.traits.iterator.IteratorSliceIter T
def beginIter {T : Type} (a : Arr T K) : Enum (SliceIt T) := ⟨⟨a.to_slice,0⟩,0#usize⟩

theorem overArray {T α : Type} (a : Arr T K)
    (inv : Nat → α → Prop) (x : α) (hx : inv 0 x)
    (f : Usize → T → Enum (SliceIt T) → α → Result (EnumFlow (SliceIt T) α))
    (advance : ∀ (i : Usize) (hi : i.val < K.val) r v, inv i.val v →
      f i (atIdx a ⟨i.val,hi⟩) r v ⦃ out => ∃ y, out = .cont (r, y) ∧ inv (i.val+1) y ⦄) :
    loop (each (iterator T) f) (beginIter a, x) ⦃ b => inv K.val b ⦄ := by
  refine enumerate (iterator T) K.val (by rw [rankEq]; exact rank.trans (by decide))
    (fun i t => t.slice = a.to_slice ∧ t.i = i)
    (fun i u => ∃ hi : i < K.val, u = atIdx a ⟨i,hi⟩) ?_ ?_ ⟨a.to_slice,0⟩ ⟨rfl,rfl⟩ inv x hx f ?_
  · rintro i ⟨s,j⟩ hi ⟨hs,hj⟩
    change s = _ at hs
    change j = _ at hj
    subst s j
    have h : i < a.to_slice.len.val := by rw [Slice.len_val, Array.length_to_slice]; exact hi
    refine ⟨atIdx a ⟨i,hi⟩, ⟨a.to_slice,i+1⟩, ?_, ⟨hi,rfl⟩, rfl,rfl⟩
    change core.slice.iter.IteratorSliceIter.next _ = _
    unfold core.slice.iter.IteratorSliceIter.next
    rw [dif_pos h]
    simp only [atIdx]
    change Result.ok (some (a.to_slice.val[i]'(by scalar_tac)), (⟨a.to_slice,i+1⟩ : SliceIt T)) = _
    simp only [Array.val_to_slice]
  · rintro ⟨s,j⟩ ⟨hs,hj⟩
    change s = _ at hs
    change j = _ at hj
    subst s j
    refine ⟨⟨a.to_slice,K.val⟩, ?_⟩
    change core.slice.iter.IteratorSliceIter.next _ = _
    unfold core.slice.iter.IteratorSliceIter.next
    rw [dif_neg (by simp)]
  · rintro i _ r v _ ⟨hi,rfl⟩ hv
    exact advance i hi r v hv

end MLKEM.Equivalence.Libcrux.Product
