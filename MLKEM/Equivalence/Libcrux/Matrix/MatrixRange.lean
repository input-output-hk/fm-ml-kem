import MLKEM.Equivalence.Libcrux.Codecs.Keys.Decode
import MLKEM.Equivalence.Libcrux.Matrix.Sampling

/-! Array operations and a counted range loop for the extracted sampler. -/

namespace MLKEM.Equivalence.Libcrux.Matrix
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

abbrev Arr := Aeneas.Std.Array
abbrev Next (r : Range) := core.iter.range.IteratorRange.next core.iter.range.StepUsize r

def atIdx {α : Type} {k : Usize} (a : Arr α k) (i : Fin k.val) : α :=
  a.val[i.val]'(by rw [a.property]; exact i.isLt)

theorem readAt {α : Type} {k : Usize} (a : Arr α k) (i : Usize) (h : i.val < k.val) :
    Array.index_usize a i = .ok (atIdx a ⟨i.val, h⟩) := by
  have sp : Array.index_usize a i ⦃ r => r = atIdx a ⟨i.val, h⟩ ⦄ := by
    step as ⟨x, hx⟩
    exact hx
  obtain ⟨_, eq, rfl⟩ := spec_imp_exists sp
  exact eq

theorem atSet {α : Type} {k : Usize} (a : Arr α k) (i : Usize) (x : α) (j : Fin k.val) :
    atIdx (a.set i x) j = if j.val = i.val then x else atIdx a j := by
  unfold atIdx
  simp only [Array.set_val_eq, List.getElem_set]
  split <;> simp_all [eq_comm]

theorem atRepeat {α : Type} {k : Usize} (a : α) (i : Fin k.val) :
    atIdx (Array.repeat k a) i = a := by
  simp [atIdx, Array.repeat_val]

theorem forInterval {α β : Type} (start n : Usize) (le : start.val ≤ n.val) (f : Range × α → Result (ControlFlow (Range × α) β))
    (I : Nat → α → Prop) (P : β → Prop) (x : α) (hx : I start.val x)
    (stop : ∀ (r : Range) y, r.start.val = n.val → r.end = n → Next r = .ok (none, r) → I n.val y →
      f (r, y) ⦃ z => ∃ a, z = .done a ∧ P a ⦄)
    (advance : ∀ (r : Range) r' y, r.start.val < n.val → r.end = n →
      Next r = .ok (some r.start, r') → I r.start.val y →
      f (r, y) ⦃ z => ∃ a, z = .cont (r', a) ∧ I (r.start.val+1) a ⦄) :
    loop f (⟨start, n⟩, x) ⦃ P ⦄ := by
  apply loop.spec_decr_nat (measure := fun p : Range × α => n.val - p.1.start.val)
    (inv := fun p => p.1.end = n ∧ p.1.start.val ≤ n.val ∧ I p.1.start.val p.2)
  · rintro ⟨r, y⟩ ⟨he, hi, h⟩
    dsimp only at he hi h ⊢
    obtain ⟨⟨o, r'⟩, eq, hnext, hend⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec r)
    rw [he] at hnext
    split at hnext
    · obtain ⟨rfl, hs⟩ := hnext
      obtain ⟨_, ret, a, rfl, ha⟩ := spec_imp_exists (advance r r' y (by assumption) he eq h)
      rw [ret, spec_ok]
      dsimp only
      exact ⟨⟨hend.trans he, by omega, by rw [hs]; exact ha⟩, by omega⟩
    · obtain ⟨rfl, hs⟩ := hnext
      have e : r' = r := by cases r'; cases r; congr
      subst r'
      have hn : r.start.val = n.val := by omega
      rw [hn] at h
      obtain ⟨_, ret, a, rfl, ha⟩ := spec_imp_exists (stop r y hn he eq h)
      rw [ret, spec_ok]
      exact ha
  · exact ⟨rfl, le, hx⟩

theorem forRange {α β : Type} (n : Usize) (f : Range × α → Result (ControlFlow (Range × α) β))
    (I : Nat → α → Prop) (P : β → Prop) (x : α) (hx : I 0 x)
    (stop : ∀ (r : Range) y, r.start.val = n.val → r.end = n → Next r = .ok (none, r) → I n.val y →
      f (r, y) ⦃ z => ∃ a, z = .done a ∧ P a ⦄)
    (advance : ∀ (r : Range) r' y, r.start.val < n.val → r.end = n →
      Next r = .ok (some r.start, r') → I r.start.val y →
      f (r, y) ⦃ z => ∃ a, z = .cont (r', a) ∧ I (r.start.val+1) a ⦄) :
    loop f (⟨0#usize, n⟩, x) ⦃ P ⦄ :=
  forInterval 0#usize n (by simp) f I P x hx stop advance

theorem mutAt {α : Type} {k : Usize} (a : Arr α k) (i : Usize) (h : i.val < k.val) :
    Array.index_mut_usize a i = .ok (atIdx a ⟨i.val, h⟩, a.set i) := by
  have sp : Array.index_mut_usize a i ⦃ r => r = (atIdx a ⟨i.val, h⟩, a.set i) ⦄ := by
    step as ⟨x, hx, hb⟩
    exact Prod.ext hx hb
  obtain ⟨_, eq, rfl⟩ := spec_imp_exists sp
  exact eq

theorem updateAt {α : Type} {k : Usize} (a : Arr α k) (i : Usize) (h : i.val < k.val) (x : α) :
    Array.update a i x = .ok (a.set i x) := by
  have sp : Array.update a i x ⦃ r => r = a.set i x ⦄ := by
    step as ⟨b, hb⟩
    exact hb
  obtain ⟨_, eq, rfl⟩ := spec_imp_exists sp
  exact eq

def Across {n : Nat} (i : Nat) (P Q : Fin n → Prop) : Prop :=
  ∀ j, if j.val < i then Q j else P j

theorem acrossNext {k i : Usize} (hi : i.val < k.val)
    {P Q P' Q' : Fin k.val → Prop}
    (h : Across i.val P Q) (hnew : Q' ⟨i.val, hi⟩)
    (same : ∀ j : Fin k.val, j.val ≠ i.val → (P' j ↔ P j) ∧ (Q' j ↔ Q j)) :
    Across (i.val+1) P' Q' := by
  intro j
  by_cases e : j.val = i.val
  · have eq : j = ⟨i.val, hi⟩ := Fin.ext e
    subst j
    simpa using hnew
  · rw [(same j e).1, (same j e).2, if_congr (show j.val < i.val+1 ↔ j.val < i.val by omega) rfl rfl]
    exact h j

end MLKEM.Equivalence.Libcrux.Matrix
