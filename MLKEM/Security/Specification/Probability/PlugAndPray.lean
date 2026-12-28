import MLKEM.Security.Specification.Gaudi.GameTactics
import MLKEM.Security.Specification.Games.LorR
import GaudisCrypt.Lib.EC.DInterval
import GaudisCrypt.Syntax.Theory
import GaudisCrypt.Logic.ECAutoStrict

/-! EasyCrypt theories/modules/PlugAndPray.eca. -/
set_option ec.strict true
namespace MLKEM.Security.Specification.PlugAndPray
open GaudisCrypt GaudisCrypt.EC

variable {tin tres tval : Type} [Inhabited tin] [Inhabited tres]
  [Inhabited tval] [DecidableEq tval]

theory_params where
  indices : List tval
  indices_not_nil : indices ≠ []

abbrev card : ℤ := size (undup indices)

moduletype Game {
  proc main (x : tin) -> tres;
}

module Guess using (G : Game) {
  proc main (x : tin) : (tval × tres) {
    var o : tres, i : tval;
    o <- call G.main ($x);
    i <$ duniform indices;
    return ($i,$o)
  };
}

/-- The game may be subprobabilistic. We quantify over the whole memory
for the post-game event and index. No separation or losslessness is needed. -/
theorem PBound (G : Game) (phi : VariableAssignment → tres → Prop)
    (psi : VariableAssignment → tres → tval) (x0 : tin) (m : VariableAssignment)
    (psi_in_indices : ∀ g o, phi g o → psi g o ∈ indices) :
    (1 / (card : ℝ)) * Pr[ G.main (x0) @ &m : phi §allGlobals §res ] =
      Pr[ Guess(G).main (x0) @ &m :
        phi §allGlobals (§res).2 ∧ (§res).1 = psi §allGlobals (§res).2 ] := by
  -- EC: byphoare ... proc. seq 1: (phi (glob G) o) (p) (1%r/card%r) _ 0%r.
  symm
  byphoare
  phoare_proc
  phoare_seq 1 : (phi §allGlobals §o) (Pr[ G.main (x0) @ &m : phi §allGlobals §res ])
    (1 / (card : ℝ)) (Pr[ G.main (x0) @ &m : ¬ phi §allGlobals §res ]) 0 True
  case invariant => exact hoareStmt_true _ _
  -- EC: call (: (glob G) = (glob G){m} /\ x = x0 ==> phi (glob G) res).
  -- EC: bypr=> &m0 @/p [#] eq_globs ->. byequiv ... by proc true.
  -- With the whole memory fixed both probability expressions coincide.
  case first_E =>
    phoare_call (?spec : phoare[ G.main (x) : §allGlobals = m ∧ §x = x0 ==> phi §allGlobals §res ] =
      (ENNReal.ofReal (Pr[ G.main (x0) @ &m : phi §allGlobals §res ])))
    · rw [phoareStmt_skip_iff]
      intro σ h
      simp_all [Lens.set_get]
    · bypr; rintro _ _ ⟨rfl, rfl⟩; rfl
  -- Supply the complementary mass explicitly without assuming total mass one.
  case first_notE =>
    phoare_call (?negSpec : phoare[ G.main (x) : §allGlobals = m ∧ §x = x0 ==> ¬ phi §allGlobals §res ] =
      (ENNReal.ofReal (Pr[ G.main (x0) @ &m : ¬ phi §allGlobals §res ])))
    · rw [phoareStmt_skip_iff]
      intro σ h
      simp_all [Lens.set_get]
    · bypr; rintro _ _ ⟨rfl, rfl⟩; rfl
  -- EC: rnd (pred1 (psi (glob G) o)); skip=> /> &m0 hphi.
  -- EC: by rewrite duniform1E psi_in_indices.
  case second_E =>
    phoare_rnd (pred1 (psi §allGlobals §o))
    rw [phoareStmt_skip_iff]
    intro σ h
    simp at h
    simp [h, psi_in_indices _ _ h, mu_pred1, duniform1E, card, pred1]
  -- EC: by hoare; auto=> /> &m0 ->.
  case second_notE =>
    simp only [ENNReal.ofReal_zero]
    phoare_hoare; hoare_auto
  case bound => intros; rw [mul_comm]; rfl
  all_goals unfold card size; repeat' apply And.intro
  all_goals positivity

theorem PBound_mult (G : Game) (phi : VariableAssignment → tres → Prop)
    (psi : VariableAssignment → tres → tval) (x0 : tin) (m : VariableAssignment)
    (psi_in_indices : ∀ g o, phi g o → psi g o ∈ indices) :
    Pr[ G.main (x0) @ &m : phi §allGlobals §res ] =
      (card : ℝ) * Pr[ Guess(G).main (x0) @ &m :
        phi §allGlobals (§res).2 ∧ (§res).1 = psi §allGlobals (§res).2 ] := by
  -- EC: move => h; rewrite -(PBound G phi psi x0 &m h); field.
  rw [← PBound G phi psi x0 m psi_in_indices, ← mul_assoc, mul_one_div]
  have hc : (card : ℝ) ≠ 0 := by
    -- EC: by rewrite eq_fromint size_eq0 undup_nilp indices_not_nil.
    simpa [card, size, undup] using indices_not_nil
  rw [div_self hc, one_mul]

end MLKEM.Security.Specification.PlugAndPray
