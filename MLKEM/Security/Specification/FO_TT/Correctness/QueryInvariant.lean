import MLKEM.Security.Specification.FO_TT.QueryLog

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt.EC
variable {α β : Type} [DecidableEq α]

/-- A stronger form of the invariant in FO_TT.ec, Corr_Adv_queryA.
All stored keys are logged and their positions differ from the selected
index. This covers both a valid position and the out-of-range case. -/
def QueryInv (m : FMap α β) (l : List α) (i count : ℤ) : Prop :=
  (l.length : ℤ) ≤ count ∧ l.Nodup ∧
  ∀ x, FMap.dom m x → x ∈ l ∧ (l.idxOf x : ℤ) ≠ i

namespace QueryInv
variable {m : FMap α β} {l : List α} {i count : ℤ}

theorem init (i : ℤ) : QueryInv (FMap.empty : FMap α β) [] i 0 := by
  simp [QueryInv, FMap.mem_empty]

theorem tick (h : QueryInv m l i count) : QueryInv m l i (count + 1) :=
  ⟨le_trans h.1 (by omega), h.2⟩

theorem record (h : QueryInv m l i count) {x : α} (fresh : x ∉ l) :
    QueryInv m (l ++ [x]) i (count + 1) := by
  refine ⟨?_, List.nodup_append_comm.mpr (by simp [fresh, h.2.1]), ?_⟩
  · simpa using h.1
  intro a ha
  obtain ⟨hal, hne⟩ := h.2.2 a ha
  exact ⟨List.mem_append_left _ hal, by rw [List.idxOf_append_of_mem hal]; exact hne⟩

theorem store (h : QueryInv m l i count) {x : α} (seen : x ∈ l)
    (other : (l.idxOf x : ℤ) ≠ i) (y : β) :
    QueryInv (FMap.set m x y) l i count := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro a ha
  rcases (FMap.mem_set m x y a).mp ha with ha | rfl
  · exact h.2.2 a ha
  exact ⟨seen, other⟩

theorem record_store (h : QueryInv m l i count) {x : α} (fresh : x ∉ l)
    (other : (l.length : ℤ) ≠ i) (y : β) :
    QueryInv (FMap.set m x y) (l ++ [x]) i (count + 1) := by
  apply (h.record fresh).store (by simp)
  simpa [List.idxOf_append_of_notMem fresh] using other

theorem selected [Inhabited α] (h : QueryInv m l i count)
    (hi : 0 ≤ i ∧ i < (l.length : ℤ)) :
    nth default l i ∈ l ∧ ¬ FMap.dom m (nth default l i) := by
  have hn : i.toNat < l.length := by omega
  rw [nth, if_pos hi.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn]
  refine ⟨List.getElem_mem hn, fun hd => (h.2.2 _ hd).2 ?_⟩
  change (l.idxOf l[i.toNat] : ℤ) = i
  rw [h.2.1.idxOf_getElem _ hn, Int.toNat_of_nonneg hi.1]

theorem find_eq_idxOf (x : α) (xs : List α) :
    GaudisCrypt.EC.find (fun a => decide (a = x)) xs = xs.idxOf x := by
  rfl

end QueryInv
end MLKEM.Security.Specification.FO_TT
