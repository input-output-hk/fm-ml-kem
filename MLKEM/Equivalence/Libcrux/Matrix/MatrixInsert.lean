import MLKEM.Equivalence.Libcrux.Matrix.MatrixSeed

/-! Insert a sampled row or column while preserving every other cell. -/

namespace MLKEM.Equivalence.Libcrux.Matrix
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

variable {k : Usize}

abbrev Mat (k : Usize) := Arr (Arr RE k) k
abbrev Iter (k : Usize) := core.array.iter.IntoIter RE k
abbrev arrayIt (k : Usize) := core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator RE k

def cell (t : Bool) (a : Mat k) (i j : Fin k.val) :=
  if t then atIdx (atIdx a j) i else atIdx (atIdx a i) j

def Copied (t : Bool) (i : Usize) (row : Arr RE k) (old : Mat k) (n : Nat)
    (v : Mat k × Bool) :=
  v.2 = t ∧ ∀ x y, cell t v.1 x y =
    if x.val = i.val ∧ y.val < n then atIdx row y else cell t old x y

def put (i j : Usize) (sample : RE) (r : Enum (Iter k)) (v : Mat k × Bool) :
    Result (EnumFlow (Iter k) (Mat k × Bool)) := do
  let (a, t) := v
  if t then
    let _ ← Array.index_usize a j
    let (b, back) ← Array.index_mut_usize a j
    let b' ← Array.update b i sample
    .ok (.cont (r, back b', true))
  else
    let _ ← Array.index_usize a i
    let (b, back) ← Array.index_mut_usize a i
    let b' ← Array.update b j sample
    .ok (.cont (r, back b', false))

theorem writeCell (t : Bool) (i j : Usize) (hi : i.val < k.val) (hj : j.val < k.val)
    (row : Arr RE k) (old a : Mat k) (r : Enum (Iter k)) (h : Copied t i row old j.val (a, t)) :
    put i j (atIdx row ⟨j.val, hj⟩) r (a, t) ⦃ z =>
      ∃ v, z = .cont (r, v) ∧ Copied t i row old (j.val+1) v ⦄ := by
  cases t <;> simp only [put] <;> step* <;>
    refine ⟨_, rfl, rfl, ?_⟩
  all_goals
    intro x y
    have prev := h.2 x y
    simp only [cell, Bool.false_eq_true, if_true, if_false] at prev ⊢
    subst_vars
    simp only [atSet]
    by_cases ex : x.val = i.val
    · have xx : x = ⟨i.val, hi⟩ := Fin.ext ex
      subst x
      by_cases ey : y.val = j.val
      · have yy : y = ⟨j.val, hj⟩ := Fin.ext ey
        subst y
        simp [atSet]
      · simp only [atSet, ey, if_false, if_true]
        simp only [show y.val < j.val+1 ↔ y.val < j.val by omega]
        simp only [eq_self] at prev
        exact prev
    · by_cases ey : y.val = j.val
      · have yy : y = ⟨j.val, hj⟩ := Fin.ext ey
        subst y
        simp [atSet, ex] at prev ⊢
        exact prev
      · simp [ex, ey] at prev ⊢
        exact prev

theorem insert (t : Bool) (i : Usize) (hi : i.val < k.val) (hk : k.val ≤ 16)
    (row : Arr RE k) (a : Mat k) :
    matrix.sample_matrix_A_loop0_loop1 ⟨row.val, 0#usize⟩ a t i ⦃ r => Copied t i row a k.val r ⦄ := by
  have eq : (fun (u, v, b) => matrix.sample_matrix_A_loop0_loop1.body i u v b) =
      each (arrayIt k) (put i) := by
    funext ⟨u, v, b⟩
    unfold matrix.sample_matrix_A_loop0_loop1.body each
    dsimp only
    congr 1
    funext ⟨o, r⟩
    rcases o with _ | ⟨j, x⟩ <;> rfl
  unfold matrix.sample_matrix_A_loop0_loop1
  rw [eq]
  apply enumerate (arrayIt k) k.val (by omega)
    (fun n w => w = row.val.drop n)
    (fun j x => ∃ h : j < k.val, x = atIdx row ⟨j, h⟩)
    _ _ row.val rfl (Copied t i row a) (a, t) (by simp [Copied]) (put i)
  · rintro j x r ⟨v, b⟩ hj ⟨_, rfl⟩ h
    have e : b = t := h.1
    subst b
    exact writeCell t i j hi hj row a v r h
  · rintro n w hn rfl
    refine ⟨_, _, ?_, ⟨hn, rfl⟩, rfl⟩
    change Result.ok ((row.val.drop n).head?, (row.val.drop n).drop 1) = _
    simp [List.head?_drop, List.getElem?_eq_getElem (show n < row.val.length by simpa using hn),
      atIdx, List.drop_drop]
    rfl
  · rintro w rfl
    refine ⟨(row.val.drop k.val).drop 1, ?_⟩
    change Result.ok ((row.val.drop k.val).head?, (row.val.drop k.val).drop 1) = _
    simp
    rfl

end MLKEM.Equivalence.Libcrux.Matrix
