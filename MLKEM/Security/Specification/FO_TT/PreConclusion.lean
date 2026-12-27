import MLKEM.Security.Specification.FO_TT.BeforeGuess
import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeQuery

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables


section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc, -Orclb1.bad, -H_bad_.c} with glob RA


variable [Countable ciphertext]
variable [Countable randomness] [Countable pkey] [Countable skey]

/-- FO_TT.ec 1979–1998. Both base one-way games plus the TT correctness and spread terms. -/
theorem pre_conclusion (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma)
    (A_count : PCVACount(A, RA))
    (A_ll : PCVALossless(A, RA)) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ Base.OW_CPA(BasePKE,AdvOW(A)).main () @ &mem : §res ] +
      ((qH + qP : ℤ) : ℝ) * Pr[ Base.OW_CPA(BasePKE,AdvOW_query(A)).main () @ &mem : §res ] +
      Pr[ PKEROM.Correctness_Adv(RO.RO.asRO,TT,AdvCorr).main () @ &mem : §res ] +
      (qV : ℝ) * gamma := by
  -- EC: by move: (OW_PCVA_gamma ...) (G1_G2 ...) ... (G3_OW_CPA_query ...) => /#.
  refine (OW_PCVA_before_guess mem gamma gs A_count A_ll).trans (add_le_add_left ?_ _)
  exact add_le_add_left (add_le_add_right (G3_OW_CPA_query mem A_count) _) _

end
end MLKEM.Security.Specification.FO_TT
