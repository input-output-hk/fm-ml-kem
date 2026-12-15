import Zswap.Security.Specification.FO_UU.CCA.CCACounter
import Zswap.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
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

section
declare module R <: T.RO.RO_T {-T.CO1.counter}

theorem count_once (b : ℤ) :
    hoare[ T.CO1(R).get : §T.CO1.counter ≤ b ==> §T.CO1.counter ≤ b + 1 ] := by
  hoare_proc; stmt_sp; stmt_wp; stmt_if
  all_goals stmt_if
  all_goals stmt_wp
  all_goals try hoare_call (: True ==> True) / T.CO1.counter
  all_goals first | exact hoareProc_true _ | ec_auto

end

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf, -T.CO1.pk, -T.CO1.sk, -T.CO1.i, -T.CO1.bad, -T.CO1.queried, -T.CO1.counter,
  -T.CountO.c_h, -T.CountO.c_cvo, -T.CountO.c_pco} with glob RA

variable [Countable ciphertext]
declare module O <: T.RO.RO_T {-RA,-CountHx2.c_ht,-CountHx2.c_hu,-T.CO1.counter,
  -T.CO1.pk,-T.CO1.sk,-T.CO1.i,-T.CO1.bad,-T.CO1.queried}

-- EC: proc. call(: CountHx2.c_ht = 0 /\ CountHx2.c_hu = 0 /\ CO1.counter <= 1 ==> ...).
theorem count_buuci (qbounds : qHT + qHU + 1 ≤ qHC)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ]) :
    hoare[ BUUCI(T.CO1(O)).find : §T.CO1.counter = 0 ==> §T.CO1.counter ≤ qHC ] := by
  hoare_proc
  hoare_call (count_corr_adv 1 A_count)
  stmt_inline 3; stmt_wp
  hoare_call (count_once O 0)
  stmt_inline*; ec_auto; ec_progress

-- EC: proc. call(: CountHx2.c_ht = 0 /\ CountHx2.c_hu = 0 /\ CO1.counter <= 2 ==> ...).
theorem count_buuc (qbounds : qHT + qHU + 2 ≤ qHC)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ]) :
    hoare[ BUUC(T.CO1(O)).find : §T.CO1.counter = 0 ==> §T.CO1.counter ≤ qHC ] := by
  hoare_proc
  hoare_call (count_corr_adv 2 A_count)
  stmt_inline 3; stmt_wp; stmt_inline 2; stmt_wp
  hoare_call (: §T.CO1.counter ≤ 1 ==> §T.CO1.counter ≤ 1 + 1)
  · hoare_proc; stmt_inline*; stmt_sp; stmt_wp; stmt_if
    all_goals stmt_if
    all_goals hoare_wp_calls
    all_goals try hoare_call (: True ==> True) / T.CO1.counter
    all_goals first | exact hoareProc_true _ | ec_auto
  hoare_call (: §T.CO1.counter ≤ 0 ==> §T.CO1.counter ≤ 1)
  · hoare_proc; stmt_inline*; stmt_sp; stmt_wp; stmt_if
    all_goals stmt_if
    all_goals hoare_wp_calls
    all_goals try hoare_call (: True ==> True) / T.CO1.counter
    all_goals first | exact hoareProc_true _ | ec_auto
  stmt_inline*; ec_auto; ec_progress

end
end Zswap.Security.Specification.FO_UU
