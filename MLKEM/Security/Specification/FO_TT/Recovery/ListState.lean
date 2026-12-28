import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeQuery

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

section
variable (A : PKEROM.PCVA_ADV) [Module.Declared A listVars]
variable (Z : Module.Varset) [Module.Declared Z listVars]

attribute [local ec_random] randd_ll

theorem Adv_find_ll
    (A_ll : PCVALossless(A, Z)) : islossless A(AdvH,AdvV).find := by
  apply A_ll(CountH(RO.RO.asRO), CountO(O_AdvOW))
  all_goals islossless

theorem AdvOWL_ll (hn : 0 < qH + qP)
    (A_ll : PCVALossless(A, Z)) : islossless AdvOWL_query(A).find := by
  have ha := Adv_find_ll A_ll
  have hr := dinter_ll 0 (qH + qP - 1) (by omega)
  islossless
  all_goals assumption

end

end MLKEM.Security.Specification.FO_TT
