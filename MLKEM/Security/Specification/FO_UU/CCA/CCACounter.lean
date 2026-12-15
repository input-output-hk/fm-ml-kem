import MLKEM.Security.Specification.FO_UU.CCAPre
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound
import GaudisCrypt.Logic.ECHoareCallOracles

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

/- EC's wp through samplings and conditionals up to the last call. -/
open Lean Elab Tactic in
elab "hoare_wp_calls" : tactic => do
  liftMetaTactic1 fun g => do return some (← ECAuto.wpAll g)

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf, -T.CO1.pk, -T.CO1.sk, -T.CO1.i, -T.CO1.bad, -T.CO1.queried, -T.CO1.counter,
  -T.CountO.c_h, -T.CountO.c_cvo, -T.CountO.c_pco} with glob RA

variable [Countable ciphertext]
declare module O <: T.RO.RO_T {-RA,-CountHx2.c_ht,-CountHx2.c_hu,-T.CO1.counter,
  -T.CO1.pk,-T.CO1.sk,-T.CO1.i,-T.CO1.bad,-T.CO1.queried}

-- EC: proc(CO1.counter <= CountHx2.c_ht + CountHx2.c_hu + 2).
-- A variable offset covers the one- and two-call challenge prefixes.
set_option maxHeartbeats 600000 in
theorem count_corr_adv (b : ℤ)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ]) :
    hoare[ A(Counted(H2B(T.CO1(O))),KEMROMx2.CCA.O(Counted(H2B(T.CO1(O))),UU2)).guess :
      §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ∧ §T.CO1.counter ≤ b ==>
      §T.CO1.counter ≤ qHT + qHU + b ] := by
  hoare_proc_to_stmt
  hoare_conseq (: _ ==> §T.CO1.counter ≤ §CountHx2.c_ht + §CountHx2.c_hu + b ∧
    (§CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU))
  case post => rintro _ _ _ _ ⟨le,t,u⟩; linarith
  apply hoare_and
  · hoare_call (: §T.CO1.counter ≤ §CountHx2.c_ht + §CountHx2.c_hu + b)
    · hoare_proc; stmt_inline*; ec_auto
    · hoare_proc; stmt_inline*; stmt_sp; stmt_wp; stmt_if
      all_goals stmt_if
      all_goals stmt_wp
      all_goals try hoare_call (: True ==> True) / T.CO1.counter, CountHx2.c_ht, CountHx2.c_hu
      all_goals first | exact hoareProc_true _ | (ec_auto; ec_progress)
    · hoare_proc; stmt_inline*; stmt_sp; stmt_wp; stmt_if
      all_goals stmt_if
      all_goals hoare_wp_calls
      all_goals try hoare_call (: True ==> True) / T.CO1.counter, CountHx2.c_ht, CountHx2.c_hu
      all_goals first | exact hoareProc_true _ | (ec_auto; ec_progress)
    · ec_auto; ec_progress
  · -- UU2.dec ignores the hash module. Normalize both applications before the call.
    have hc := @A_count (KEMROMx2.POracle_x2.mk ⟨H2B(T.CO1(O)).get1, H2B(T.CO1(O)).get2⟩) ⟨by fp_finite,by fp_disjoint⟩
      (KEMROMx2.CCA.O(H1,UU2)) ⟨by fp_finite,by fp_disjoint⟩
    simp only [KEMROMx2.CCA.O.apply_simp, KEM_ROM_x2.CCA.O.dec.apply_simp,
      UU2.apply_simp, UU2.dec.apply_simp, KEM.Scheme.dec.mk_simp, Counted.apply_simp,
      Counted.get1.apply_simp, Counted.get2.apply_simp, KEM_ROM_x2.Oracle_x2.get1.mk_simp,
      KEM_ROM_x2.Oracle_x2.get2.mk_simp] at hc ⊢
    simp only [KEM_ROM_x2.POracle_x2.mk, KEM_ROM_x2.POracle_x2.get1,
      KEM_ROM_x2.POracle_x2.get2, KEMROMx2.POracle_x2.mk,
      KEMROMx2.POracle_x2.get1, KEMROMx2.POracle_x2.get2, Module.pair_fst_snd'] at hc ⊢
    hoare_call hc
    ec_auto; ec_progress

end
end MLKEM.Security.Specification.FO_UU
