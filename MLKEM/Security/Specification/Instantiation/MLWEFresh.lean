import MLKEM.Security.Specification.Instantiation.MLWEAlgebraicCCA

/-! Local MLWE variables can always be chosen fresh for the finite
adversary state. No additional restriction on the source game is needed. -/
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi

private theorem slot_fresh (vs : List VariableName) (w : VariableName)
    (len : (freshName vs).length ≤ w.name.length) :
    (⨆ v ∈ vs, (varLens v).footprint) ≤ (varLens w).footprintᶜ := by
  refine iSup₂_le fun v hv => ?_
  have hne : v ≠ w := by
    rintro rfl
    have hlen : (freshName vs).length = (vs.map fun u => u.name.length).sum + 1 := by
      simp [freshName, String.length]
    have hle : v.name.length ≤ (vs.map fun u => u.name.length).sum :=
      List.le_sum_of_mem (List.mem_map.mpr ⟨v,hv,rfl⟩)
    omega
  haveI := varLens_disjoint hne
  exact Lens.footprint_le_compl_of_disjoint (varLens v) (varLens w)

theorem fresh_slots [Models.Gaudi.Params] {RA : Footprint VariableAssignment} (h : RA.FinitelySupported) :
    ∃ slots, Separated slots RA := by
  obtain ⟨vs,hvs⟩ := h
  refine ⟨freshName vs, ⟨⟨vs,hvs⟩, ?_⟩⟩
  rw [Footprint.le_compl_comm]
  repeat' apply sup_le
  all_goals
    rw [Footprint.le_compl_comm]
    refine le_trans hvs (slot_fresh vs _ ?_)
    simp

end MLKEM.Security.Specification.Formosa
