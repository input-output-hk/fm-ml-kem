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
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc, -Orclb1.bad, -H_bad_.c,
  -Base.OWL_CPA.pk, -Base.OWL_CPA.sk, -Base.OWL_CPA.m, -Base.OWL_CPA.cc, -Base.OWL_CPA.l,
  -Base.OWvsIND.Bowl.m0, -Base.OWvsIND.Bowl.m1, -Base.OWvsIND.Bowl.pk, -Base.OWvsIND.Bowl.l,
  -Base.BOWp.m''} with glob RA

variable [Countable ciphertext]

attribute [local ec_random] randd_ll

theorem Adv_find_ll
    (A_ll : PCVALossless(A, RA)) : islossless A(AdvH,AdvV).find := by
  apply A_ll(CountH(RO.RO.asRO), CountO(O_AdvOW))
  all_goals islossless

theorem AdvOWL_ll (hn : 0 < qH + qP)
    (A_ll : PCVALossless(A, RA)) : islossless AdvOWL_query(A).find := by
  have ha := Adv_find_ll A_ll
  have hr := dinter_ll 0 (qH + qP - 1) (by omega)
  islossless
  all_goals assumption

end

end MLKEM.Security.Specification.FO_TT
