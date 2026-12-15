import GaudisCrypt.Logic.PrTactics

/-! Probability rules used in PKE_ROM.ec. Both use Gaudi's existing
probability and relational rules and work for subprobabilities. -/

namespace GaudisCrypt

variable {sig : ProcedureSignature}

/-- EC's rewrite Pr[mu_split B]. -/
theorem Pr_mu_split (p : Procedure sig) (a : sig.ParamType) (m : VariableAssignment)
    (E B : sig.ret → VariableAssignment → Prop) :
    (p.Pr a m E : ℝ) = p.Pr a m (fun r g => E r g ∧ B r g) +
      (p.Pr a m (fun r g => E r g ∧ ¬ B r g) : ℝ) := by
  have split : (p.Pr a m E : ENNReal) = p.Pr a m (fun r g => E r g ∧ B r g) +
      (p.Pr a m (fun r g => E r g ∧ ¬ B r g) : ENNReal) := by
    rw [Procedure.Pr_eq_ewp, Procedure.Pr_eq_ewp, Procedure.Pr_eq_ewp, ← Procedure.ewp_add]
    congr 1
    funext r g
    by_cases h : B r g <;> by_cases he : E r g <;> simp [indicatorE, h, he]
  have eq := congrArg ENNReal.toReal split
  rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.coe_ne_top] at eq
  simpa using eq

/-- EC's byequiv : (bad), for a common initial memory, input and bad event. -/
theorem Procedure.Pr_abs_sub_le_bad {p q : Procedure sig}
    {a : sig.ParamType} {m : VariableAssignment} {E F bad : sig.ret → VariableAssignment → Prop}
    (h : prhlProc (fun x g y g' => x = y ∧ g = g') p q
      (fun r g s g' => (bad r g ↔ bad s g') ∧ (¬ bad s g' → (E r g ↔ F s g')))) :
    |(p.Pr a m E : ℝ) - q.Pr a m F| ≤ q.Pr a m bad :=
  Procedure.Pr_abs_sub_le_of_prhlProc_upto h (bad₁ := bad)
    (fun _ _ _ _ h => h.1) (fun _ _ _ _ h => h.2) ⟨rfl,rfl⟩

/-- Infer the common event directly from the probability on the right. -/
macro "byequiv_bad" : tactic =>
  `(tactic| (refine Procedure.Pr_abs_sub_le_bad ?_; beta_reduce))

end GaudisCrypt
