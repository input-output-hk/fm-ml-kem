import MLKEM.Security.Specification.Instantiation.MLWEAlgebraicCCA

/-! Local MLWE variables can always be chosen fresh for the finite
adversary state. No additional restriction on the source game is needed. -/
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi

private theorem slot_fresh (R : Finset VariableName) (w : VariableName)
    (len : (freshName R.toList).length ≤ w.name.length) : w ∉ R := by
  intro hw
  have hlen : (freshName R.toList).length =
      (R.toList.map fun u => u.name.length).sum + 1 := by
    simp [freshName, String.length]
  have hle : w.name.length ≤ (R.toList.map fun u => u.name.length).sum :=
    List.le_sum_of_mem (List.mem_map.mpr ⟨w, Finset.mem_toList.mpr hw, rfl⟩)
  omega

theorem fresh_slots [Models.Gaudi.Params] (RA : Finset VariableName) :
    ∃ slots, Separated slots RA := by
  refine ⟨freshName RA.toList, ?_⟩
  unfold Separated
  simp only [Finset.disjoint_union_right, Finset.disjoint_singleton_right]
  repeat' constructor
  all_goals exact slot_fresh RA _ (by simp)

end MLKEM.Security.Specification.Formosa
