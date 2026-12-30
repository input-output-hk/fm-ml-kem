import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeBound
import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeRecovery
import MLKEM.Security.Specification.FO_TT.Reencryption.ReencryptCorrectness
import MLKEM.Security.Specification.FO_TT.Match.SpreadBound

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

noncomputable abbrev recoveryVars : Finset VariableName :=
  validityVars ∪ (by
    ec_region O_AdvOW.pk, Base.OW_CPA.pk, Base.OW_CPA.sk, Base.OW_CPA.m, Base.OW_CPA.m',
      Base.OW_CPA.cc, Orclb1.bad, H_bad_.c)

section
variable (A : PKEROM.PCVA_ADV) [Module.Declared A recoveryVars]
variable (Z : Module.Varset) [Module.Declared Z recoveryVars]

variable [Countable ciphertext]
variable [Countable randomness] [Countable pkey] [Countable skey]

/-- Combine the spread and correctness bounds. The remaining event
is a successful decryption whose message is in the adversary's log. -/
theorem OW_PCVA_before_guess (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma)
    (A_count : PCVACount(A, Z))
    (A_ll : PCVALossless(A, Z)) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ Base.OW_CPA(BasePKE,AdvOW(A)).main () @ &mem : §res ] +
      Pr[ G3(A).main () @ &mem :
        dec (§PKEROM.OW_PCVA.sk).2 §PKEROM.OW_PCVA.cc = some §Gm.m ∧
        FMap.dom §RO.RO.m §Gm.m ] +
      Pr[ PKEROM.Correctness_Adv(RO.RO.asRO,TT,AdvCorr).main () @ &mem : §res ] +
      (qV : ℝ) * gamma := by
  refine (OW_PCVA_gamma mem gamma gs A_count A_ll).trans (add_le_add_left ?_ _)
  refine (G1_G2 mem A_ll).trans (add_le_add ?_ (G2_correctness mem))
  exact (G2_G3 mem A_ll).trans (add_le_add_left (G3_OW_CPA mem) _)

end
end MLKEM.Security.Specification.FO_TT
