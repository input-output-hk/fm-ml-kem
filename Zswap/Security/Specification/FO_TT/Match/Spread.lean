import GaudisCrypt.Logic.FelInner
import Zswap.Security.Specification.FO_TT.Match.MatchValidity

set_option ec.strict true
namespace Zswap.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))

/-! FO_TT.ec 1414–1434, 1482–1497. The extra counter guard is always
satisfied on the first selected call. It makes the FEL premise on
subsequent calls explicit. -/
module Orclb1' : Hybrid0.Orclb {
  proc leaks = Orclb_(RO.RO.asRO).leaks;
  proc orclL = Orclb_(RO.RO.asRO).orclL;
  proc orclR (x : plaintext × (pkey × skey) × ciphertext) : Bool {
    var r : randomness;
    if (($x).2.1 ∈ kg.support ∧ $H_bad_.c < 1) {
      r <$ randd;
      RO.RO.m <- FMap.set $RO.RO.m ($x).1 $r;
      Orclb1.bad <- ($Orclb1.bad || decide (enc $r ($x).2.1.1 ($x).1 = ($x).2.2));
    }
    H_bad_.c <- $H_bad_.c + 1;
    return false
  };
}

def gamma_spread_ok (gamma : ℝ) : Prop :=
  ∀ pk sk m c, (pk, sk) ∈ kg.support → mu randd (fun r => enc r pk m = c) ≤ gamma

theorem ge0_gamma_spread (gamma : ℝ) (gs : gamma_spread_ok gamma) : 0 ≤ gamma := by
  -- EC: have := witness_support predT kg; rewrite kg_ll /= => pkskH.
  obtain ⟨⟨pk,sk⟩, h⟩ : ∃ k, k ∈ kg.support := by
    by_contra! h
    have H := (is_lossless_iff_expected _).mp kg_ll
    rw [SubProbability.expected_eq_zero_of_support (fun k hk => (h k hk).elim)] at H
    exact zero_ne_one H
  -- The spread hypothesis applies to every ciphertext.
  exact ENNReal.toReal_nonneg.trans (gs pk sk default default h)

-- Keep the named procedure call visible to Gaudi's FEL tactic.
module Selected : Hybrid0.Orcl {
  proc orcl (x : plaintext × (pkey × skey) × ciphertext) : Bool {
    var b : Bool;
    b <- call Orclb1'.orclR ($x);
    return $b
  };
}

section
declare module HA <: Hybrid0.AdvOrclb {-RO.RO.m, -Orclb1.bad, -RO.FRO.m, -H_bad_.c} with glob RA
variable [Countable pkey] [Countable skey] [Countable ciphertext]
theorem HA_gamma (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma) :
    Pr[ H_bad_(HA(Orclb,Selected)).main () @ &mem :
      §Orclb1.bad ∧ §H_bad_.c ≤ 1 ] ≤ gamma := by
  -- FEL expects the underlying single-procedure arrow.
  letI : Module.Declared (M := Module.Arr (Hybrid0.Orclb ×ₘ Hybrid0.Orcl) (Module.Proc _)) HA ⊥ := ⟨by fp_finite, by fp_disjoint⟩
  byphoare (: True ==> _)
  · phoare_proc
    -- EC: fel 2 H_bad_.c (fun _, gamma_spread) 1 Orclb1.bad []=> //.
    fel §H_bad_.c (fun _ => ENNReal.ofReal gamma) 1 (§Orclb1.bad)
      [Orclb1'.orclR : §H_bad_.c < 1]
    case sum => rw [Finset.sum_const, Int.card_Ico]; exact le_of_eq (by norm_num; rfl)
    case init => ec_auto
    case incr => intro c; hoare_proc; ec_auto; ec_progress
    case same => intro c; hoare_proc; ec_auto; ec_progress
    case keep => hoare_proc; ec_auto; ec_progress
    -- EC: proc; wp; if; wp. rnd; ... apply (gs_ok pk sk m{1} c{1} hsk).
    case step =>
      phoare_proc
      stmt_wp
      stmt_if <;> phoare_auto <;> intros
      · rename_i b c x h
        simp [h.1.1]
        exact expected_le_of_mu_le (gs _ _ _ _ (of_decide_eq_true h.2).1)
      · rename_i b c x h
        simp [indicatorE, h.1.1]
  · exact ge0_gamma_spread gamma gs

end
end Zswap.Security.Specification.FO_TT
