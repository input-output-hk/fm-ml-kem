import GaudisCrypt.Logic.DeclareModule

open GaudisCrypt

namespace MLKEM.Security.Specification

/-- A reduction inherits the adversary's declared region and adds its own
finite set of globals. A nested oracle may use only part of that region. -/
theorem extendGlob {M N : Type 1} [IsModule M] [IsModule N] (A : M) (B : N)
    {R S : Footprint VariableAssignment} [h : Module.ECGlob A R]
    (finite : S.FinitelySupported) (bound : FVP.fvP B ≤ FVP.fvP A ⊔ S) :
    Module.ECGlob B (R ⊔ S) := by
  obtain ⟨G, hG, le⟩ := h.base
  refine ⟨(h.finite.sup finite).mono bound, bound.trans (sup_le_sup_right h.le _), ?_⟩
  exact ⟨G ⊔ S, hG.sup finite,
    sup_le (le.trans (Footprint.glob_mono le_sup_left)) (Footprint.le_glob_of_le le_sup_right)⟩

end MLKEM.Security.Specification
