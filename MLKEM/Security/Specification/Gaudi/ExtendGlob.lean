import GaudisCrypt.Logic.DeclareModule
import GaudisCrypt.Logic.ModuleFootprint

open GaudisCrypt

namespace MLKEM.Security.Specification

/-- A reduction inherits the adversary's declared region and adds its own
finite set of globals. A nested oracle may use only part of that region. -/
theorem extendGlob {M N : Type 1} [IsModule M] [IsModule N] (A : M) (B : N)
    {R S : Footprint VariableAssignment} [h : Module.ECGlob A R]
    (finite : S.FinitelySupported := by fp_finite) (bound : FVP.fvP B ≤ FVP.fvP A ⊔ S) :
    Module.ECGlob B (R ⊔ S) := by
  obtain ⟨G, hG, le⟩ := h.base
  refine ⟨(h.finite.sup finite).mono bound, bound.trans (sup_le_sup_right h.le _), ?_⟩
  exact ⟨G ⊔ S, hG.sup finite,
    sup_le (le.trans (Footprint.glob_mono le_sup_left)) (Footprint.le_glob_of_le le_sup_right)⟩

/-- A module excluded from two sets of globals stays outside their union.
Expose both bounds to Gaudi when a cloned game uses a mixture of the sets. -/
theorem combineRestrictions {M : Type 1} [IsModule M] {A : M}
    {R S T : Footprint VariableAssignment} [g : Module.ECGlob A R]
    (_ : Module.Declared A S) [hr : Footprint.Restricted R S] (h : Footprint.Restricted R T) :
    R ≤ (S ⊔ T)ᶜ ∧ FVP.fvP A ≤ (S ⊔ T)ᶜ := by
  have hj := (Footprint.le_compl_comm _ _).mpr (sup_le
    ((Footprint.le_compl_comm _ _).mp hr.restr) ((Footprint.le_compl_comm _ _).mp h.restr))
  exact ⟨hj, g.le.trans hj⟩

/-- A reduction inherits a restriction if the globals it adds also avoid
the excluded set. Both the extended region and the bound come from ECGlob. -/
theorem declareExtension {M : Type 1} [IsModule M] {B : M}
    {R S T : Footprint VariableAssignment} (g : Module.ECGlob B (R ⊔ S))
    (h : Footprint.Restricted R T) (sep : S ≤ Tᶜ := by fp_disjoint) : Module.Declared B T :=
  ⟨g.finite, g.le.trans (sup_le h.restr sep)⟩

/-- A reduction inherits an exclusion when its own globals also avoid
that region. Use the same decomposition as for the module declaration. -/
theorem restrictExtension {M : Type 1} [IsModule M] {B : M}
    {R S T : Footprint VariableAssignment} (_ : Module.ECGlob B (R ⊔ S))
    [h : Footprint.Restricted R T] (fin : S.FinitelySupported := by fp_finite)
    (sep : S ≤ Tᶜ := by fp_disjoint) : Footprint.Restricted (R ⊔ S) T :=
  ⟨h.finite.sup fin, sup_le h.restr sep⟩

end MLKEM.Security.Specification
