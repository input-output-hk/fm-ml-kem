import GaudisCrypt.Logic.ConcreteFootprint

/-! Extend fp_module to a simultaneous return into a local and a global.
The remaining setter condition compares two memories agreeing on a
tuple of globals. Writing back the unchanged components is the identity. -/
namespace GaudisCrypt

macro "within_mixed" : tactic =>
  `(tactic| (
    run_tac Lean.Elab.Tactic.liftMetaTactic (stmtPredSplit ``StmtWithHoles.Within ·)
    all_goals
      first
      | (intro v g σ h
         have hr := (Prod.mk.inj h.symm).2
         try simp only [Lens.pair, Prod.mk.injEq] at hr
         simp_reads
         simp only [hr, Lens.get_set]
         try rfl
         done)
      | within_lens))

open Lean Elab Tactic in
elab "fp_module_mixed " X:term : tactic => do
  let close ← `(tactic| exact (FVP.fvP_proc_le_of_within (X := $X) _ (by within_mixed)
    (by within_mixed)).trans (by
      simp only [Footprint.lens_pair]
      exact le_sup_of_le_right le_rfl))
  FpModule.go close (← getMainGoal)

end GaudisCrypt
