import Zswap.Security.Specification.Probability.PlugAndPray
import Zswap.Security.Specification.Gaudi.Events

/-! EasyCrypt's Means theory. The event sees the whole final memory.
A finite set covering the support replaces its list enumeration. -/

set_option ec.strict true
namespace Zswap.Security.Specification.Means
open GaudisCrypt GaudisCrypt.EC

variable {input output : Type} [Inhabited input] [Inhabited output]
theory_params where
  d : SubProbability input

moduletype Worker {
  proc work (x : input) -> output;
}

module Rand using (W : Worker) {
  proc main () : (input × output) {
    var x : input, r : output;
    x <$ d;
    r <- call W.work ($x);
    return ($x,$r)
  };
}

theorem prCond (A : Worker) (m : VariableAssignment) (v : input)
    (ev : input → VariableAssignment → output → Prop) :
    Pr[ Rand(A).main () @ &m : ev v §allGlobals (§res).2 ∧ v = (§res).1 ] =
    (mu d (fun x => v = x)) * Pr[ A.work (v) @ &m : ev v §allGlobals §res ] := by
  -- EC: byphoare ... proc. seq 1: (v = x) (mu1 d v) pr 1%r 0%r ...
  -- Exact pHL uses the complementary mass in the fourth branch.
  byphoare
  phoare_proc
  phoare_seq 1 : (v = §x) (mu d (fun x => v = x)) (Pr[ A.work (v) @ &m : ev v §allGlobals §res ])
    (mu d (fun x => ¬ v = x)) 0 (§allGlobals = m)
  case invariant => hoare_auto
  -- EC: by rnd.
  case first_E =>
    phoare_rnd (fun x => v = x); phoare_auto
  case first_notE =>
    phoare_rnd (fun x => ¬ v = x); phoare_auto
  -- EC: call (: (glob A) = (glob A){m} /\ x = v ==> ev v (glob A) res).
  case second_E =>
    phoare_call (?spec : phoare[ A.work (x) : §allGlobals = m ∧ §x = v ==> ev v §allGlobals §res ] =
      (ENNReal.ofReal (Pr[ A.work (v) @ &m : ev v §allGlobals §res ])))
    · phoare_skip_globals
    · bypr; rintro _ _ ⟨rfl,rfl⟩; rfl
  -- EC: by hoare => /=; call (: true); auto=> /#.
  case second_notE =>
    simp only [ENNReal.ofReal_zero]
    phoare_hoare
    hoare_call (: True ==> True)
    · exact hoareProc_true _
    hoare_auto
  all_goals simp [mu]; positivity

theorem introOrs (A : Worker) (m : VariableAssignment) (ev : input → VariableAssignment → output → Prop)
    (s : Finset input) (hs : ∀ x ∈ d.support, x ∈ s) :
    Pr[ Rand(A).main () @ &m : ev (§res).1 §allGlobals (§res).2 ] =
    Pr[ Rand(A).main () @ &m : ev (§res).1 §allGlobals (§res).2 ∧ (§res).1 ∈ s ] := by
  -- EC: byequiv (: ={glob A} ==> ={glob A, res} /\ (fst res{1}) \in d).
  byequiv
  equiv_proc
  equiv_call
  ec_auto; ec_prep; grind

theorem Mean (A : Worker) (m : VariableAssignment) (ev : input → VariableAssignment → output → Prop)
    (s : Finset input) (hs : ∀ x ∈ d.support, x ∈ s) :
    Pr[ Rand(A).main () @ &m : ev (§res).1 §allGlobals (§res).2 ] =
    ∑ v ∈ s, mu d (fun x => v = x) * Pr[ A.work (v) @ &m : ev v §allGlobals §res ] := by
  classical
  -- EC: have:= introOrs A &m ev _=> //= ->. elim: (to_seq (support d)) ...
  rw [introOrs A m ev s hs]
  clear hs
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Finset.notMem_empty, and_false]
    byphoare
    phoare_proc
    simp only [ENNReal.ofReal_zero]
    phoare_hoare
    hoare_call (: True ==> True)
    · exact hoareProc_true _
    hoare_auto
  | @insert v s h ih =>
    rw [Finset.sum_insert h, ← ih, ← prCond A m v ev]
    -- EC: rewrite Pr[mu_disjoint]. Split on equality to the new index.
    rw [Pr_mu_split (sig := procsig () → (input × output)) _ _ _ _ (fun r _ => v = r.1)]
    congr 1
    · byequiv
      equiv_proc; equiv_call; ec_auto; ec_prep; grind
    · byequiv
      equiv_proc; equiv_call; ec_auto; ec_prep; grind

theorem Mean_uni (A : Worker) (m : VariableAssignment) (ev : input → VariableAssignment → output → Prop)
    (s : Finset input) (hs : ∀ x ∈ d.support, x ∈ s) (r : ℝ) (hr : ∀ x ∈ s, mu1 d x = r) :
    Pr[ Rand(A).main () @ &m : ev (§res).1 §allGlobals (§res).2 ] =
    r * ∑ v ∈ s, Pr[ A.work (v) @ &m : ev v §allGlobals §res ] := by
  -- EC: have := Mean A &m ev => /= -> //. rewrite mulr_sumr.
  rw [Mean A m ev s hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have h : (fun x => v = x) = pred1 v := by funext x; exact propext eq_comm
  rw [h, mu_pred1, hr v hv]

end Zswap.Security.Specification.Means
