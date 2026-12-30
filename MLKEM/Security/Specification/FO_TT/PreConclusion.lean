import MLKEM.Security.Specification.FO_TT.BeforeGuess
import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeQuery

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

section
variable (A : PKEROM.PCVA_ADV) [Module.Declared A recoveryVars]
variable (Z : Module.Varset) [Module.Declared Z recoveryVars]

variable [Countable ciphertext]
variable [Countable randomness] [Countable pkey] [Countable skey]

/-- FO_TT.ec 1979–1998. Both base one-way games plus the TT correctness and spread terms. -/
theorem pre_conclusion (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma)
    (A_count : PCVACount(A, Z))
    (A_ll : PCVALossless(A, Z)) :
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
