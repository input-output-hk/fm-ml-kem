import MLKEM.Security.Specification.FO_TT.ReductionCount
import MLKEM.Security.Specification.FO_TT.PreConclusion
import MLKEM.Security.Specification.FO_TT.Correctness.Correctness

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc, -Orclb1.bad, -H_bad_.c,
  -CO1.pk, -CO1.sk, -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad} with glob RA

variable [Countable ciphertext]
variable [Countable randomness] [Countable pkey] [Countable skey]

attribute [local ec_random] dplaintext_ll randd_ll

set_option maxHeartbeats 650000 in
theorem AdvCorr_correctness (mem : VariableAssignment)
    (counts : qH + qP + 1 = qHC)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : PCVACount(A, RA))
    (A_ll : PCVALossless(A, RA)) :
    Pr[ PKEROM.Correctness_Adv(RO.RO.asRO,TT,AdvCorr).main () @ &mem : §res ] ≤
    ((qH + qP + 2 : ℤ) : ℝ) *
      Pr[ Base.Correctness_Adv(BasePKE,B(AdvCorr,RO.RO.asRO)).main () @ &mem : §res ] := by
  rw [show ((qH + qP + 2 : ℤ) : ℝ) = (qHC : ℝ) + 1 by rw [← counts]; push_cast; ring]
  -- EC: move: (correctness (AdvCorr(A)) &m qhc_small _ _).
  refine correctness(AdvCorr, (by ec_region RA, CountO.c_h, CountO.c_cvo, CountO.c_pco,
    PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, Gm.m, Gm.r, Gm.log, Gm.bad_corr)) mem small ?_ ?_
  · -- EC: move => RO; proc;wp. call (corr_red_count RO).
    intro RO0 _
    exact AdvCorr_count(RO0) counts A_count
  · -- EC: move => H0 H0_ll;proc;inline *;wp. by call(_: true); islossless.
    intro H0 _ hll
    islossless
    all_goals try assumption
    apply A_ll((_), (_))
    all_goals islossless
    all_goals assumption

/-- FO_TT.ec 2005–2042. One-wayness with plaintext and ciphertext
validity oracles reduces to two base recovery games, base correctness
and the spread term. -/
theorem conclusion (mem : VariableAssignment) (gamma : ℝ)
    (counts : qH + qP + 1 = qHC)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (gs : gamma_spread_ok gamma)
    (A_count : PCVACount(A, RA))
    (A_ll : PCVALossless(A, RA)) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ Base.OW_CPA(BasePKE,AdvOW(A)).main () @ &mem : §res ] +
      ((qH + qP : ℤ) : ℝ) * Pr[ Base.OW_CPA(BasePKE,AdvOW_query(A)).main () @ &mem : §res ] +
      ((qH + qP + 2 : ℤ) : ℝ) *
        Pr[ Base.Correctness_Adv(BasePKE,B(AdvCorr,RO.RO.asRO)).main () @ &mem : §res ] +
      (qV : ℝ) * gamma := by
  -- EC: move: (pre_conclusion &m gamma_spread gs_ok A_count A_ll).
  refine (pre_conclusion mem gamma gs A_count A_ll).trans (add_le_add_left ?_ _)
  apply add_le_add_right
  exact AdvCorr_correctness mem counts small A_count A_ll

end
end MLKEM.Security.Specification.FO_TT
