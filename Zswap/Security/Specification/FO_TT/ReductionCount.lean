import GaudisCrypt.Logic.ECSeqHoare
import Zswap.Security.Specification.FO_TT.Reencryption.ReencryptLog
import Zswap.Security.Specification.FO_TT.Reencryption.ReencryptBound
import Zswap.Security.Specification.FO_TT.PreConclusion
import GaudisCrypt.Logic.ECHoareCallOracles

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

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -CO1.pk, -CO1.sk,
  -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad} with glob RA

-- EC: lemma corr_red_count (RO <: RO.RO {-CountO, -RA, -CO1, -Gm, -OW_PCVA}).
declare module O <: RO.RO_T {-CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -RA, -CO1.counter,
  -CO1.pk, -CO1.sk, -CO1.i, -CO1.queried, -CO1.bad, -Gm.log, -Gm.m, -Gm.r, -Gm.bad_corr,
  -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc}

variable [Countable ciphertext]
theorem corr_red_count
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ]) :
    hoare[ A(CountH(H(CO1(O))),CountO(G2_O(CO1(O)))).find :
      §CO1.counter = 1 ∧ §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
      §CO1.counter ≤ 1 + qH + qP ] := by
  -- EC: conseq (: CO1.counter <= CountO.c_pco + CountO.c_h + 1 ==> ...)
  hoare_proc_to_stmt
  hoare_conseq (: _ ==> §CO1.counter ≤ §CountO.c_pco + §CountO.c_h + 1 ∧
    (§CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP))
  case post =>
    rintro _ _ _ _ ⟨le,h,_,p⟩
    exact le.trans (by linarith)
  apply hoare_and
  · -- EC: proc(CO1.counter <= CountO.c_pco + CountO.c_h + 1).
    hoare_call (: §CO1.counter ≤ §CountO.c_pco + §CountO.c_h + 1)
    · hoare_proc; stmt_inline*; ec_auto
    · hoare_proc; stmt_inline*; stmt_sp; stmt_wp; stmt_if
      · stmt_sp; stmt_if <;> stmt_if
        all_goals stmt_wp
        all_goals try hoare_call (: True ==> True) / CO1.counter, CountO.c_h, CountO.c_pco
        all_goals first | exact hoareProc_true _ | (ec_auto; ec_progress)
      · ec_auto; ec_progress
    · hoare_proc; stmt_inline*; stmt_sp; stmt_wp; stmt_if
      · stmt_sp; stmt_if <;> stmt_if
        all_goals stmt_wp
        all_goals try hoare_call (: True ==> True) / CO1.counter, CountO.c_h, CountO.c_pco
        all_goals first | exact hoareProc_true _ | (ec_auto; ec_progress)
      · ec_auto; ec_progress
    · ec_auto; ec_progress
  · -- EC: (A_count (H(CO1(RO))) (G2_O(CO1(RO)))).
    have Hc := @A_count (H(CO1(O))) ⟨by fp_finite,by fp_disjoint⟩
      (G2_O(CO1(O))) ⟨by fp_finite,by fp_disjoint⟩
    hoare_call Hc
    ec_auto

attribute [local ec_random] dplaintext_ll

theorem AdvCorr_count (counts : qH + qP + 1 = qHC)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ]) :
    hoare[ AdvCorr(CO1(O)).find :
      §CO1.counter = 0 ==> §CO1.counter ≤ qHC ] := by
  -- EC: call (corr_red_count RO). inline *;wp;conseq />.
  hoare_proc; stmt_wp
  hoare_call (corr_red_count A_count)
  stmt_inline*; stmt_wp
  hoare_seq 6 : (§CO1.counter = 0)
  · ec_auto
  · -- EC: if;if. ... wp;call(_:true);auto => /#.
    stmt_sp; stmt_if <;> stmt_if
    all_goals stmt_wp
    all_goals try hoare_call (: True ==> True) / CO1.counter
    all_goals first | exact hoareProc_true _ | (ec_auto; ec_progress)

end
end Zswap.Security.Specification.FO_TT
