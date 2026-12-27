import GaudisCrypt.Logic.StmtSwapCall
import GaudisCrypt.Logic.PHoareExactTactics
import GaudisCrypt.Logic.PHoareRnd

/-! Commuting a global sample with a call returning into another global.
The swap rule checks which globals the callee can access. This normalization
handles the two ways those writes appear around the returned memory. -/

namespace GaudisCrypt

theorem swap_global_result {α β : Type} (x : Lens α VariableAssignment)
    (y : Lens β VariableAssignment) [Lens.Disjoint x y] (a : α) (b : β)
    (g : VariableAssignment) (σ : ProgramState) :
    x.intoGlobal.set a (ProgramState.globalL.set (y.set b g) σ) =
    y.intoGlobal.set b (x.intoGlobal.set a (ProgramState.globalL.set g σ)) := by
  rw [← Lens.set_outward y.intoGlobal x.intoGlobal]
  rfl

/-- Convert the real bound on mu into the upper bound used by pHL. -/
theorem EC.expected_le_of_mu_le {α : Type} {d : SubProbability α} {E : α → Prop}
    {r : ℝ} (h : EC.mu d E ≤ r) :
    (d.expected fun x => indicatorE (E x)) ≤ ENNReal.ofReal r := by
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top
    (SubProbability.expected_le_one d (fun x => indicatorE_le_one (E x)))
  simpa only [EC.mu, ENNReal.ofReal_toReal fin] using ENNReal.ofReal_le_ofReal h

/-- An upper bound for a single sampling with the sampled event as postcondition. -/
macro "phoare_rnd_bound" : tactic =>
  `(tactic| (
    phoare_auto
    intros
    try simp only [indicatorE_mul_fold]
    apply EC.expected_le_of_mu_le))

/-- EC's trivial when the postcondition holds independently of the code. -/
macro "hoare_trivial" : tactic =>
  `(tactic| (refine hoare_post (hoareStmt_true _ _) ?_; simp))

end GaudisCrypt
