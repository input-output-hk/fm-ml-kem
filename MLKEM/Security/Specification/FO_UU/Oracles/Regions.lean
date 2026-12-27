import GaudisCrypt.Logic.DeclareModule

namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt

/-- Check the globals of a reduction against a region written with the
clone aliases. The same region can serve several different reductions. -/
theorem declared_of_region {M : Type 1} [IsModule M] {B : M} {S : Finset VariableName}
    (R : Finset VariableName) (g : Module.ECGlob B R := by fp_disjoint)
    (r : RestrictedRegion R S := by fp_disjoint) : Module.Declared B S :=
  ⟨Disjoint.mono_left g.le r.restr⟩

end MLKEM.Security.Specification.FO_UU
