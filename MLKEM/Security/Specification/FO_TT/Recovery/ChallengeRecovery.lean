import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeGame

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables


section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc}

variable [Countable ciphertext]

-- Normalize both oracle calls and the inlined recovery game in the same equivalence.
set_option maxHeartbeats 320000 in
theorem G3_OW_CPA (mem : VariableAssignment) :
    Pr[ G3(A).main () @ &mem : §res ] ≤
    Pr[ Base.OW_CPA(BasePKE,AdvOW(A)).main () @ &mem : §res ] := by
  -- EC: byequiv => //; proc.
  byequiv
  equiv_proc
  -- EC: inline{2} OW_CPA(BasePKE, AdvOW(A)).O.pco AdvOW(A).find BasePKE.dec; wp.
  stmt_inline{2} 3; stmt_inline{2} 3; stmt_inline{2} 2
  stmt_wp
  -- EC: swap{2} 7 -6.
  -- The inlined initialization is deterministic and commutes by equiv_auto.
  equiv_call (_ : ={glob A} ∧ ={RO.RO.m, PKEROM.OW_PCVA.cc, O_AdvOW.pk} ∧
    §PKEROM.OW_PCVA.cc{1} = §Base.OW_CPA.cc{2})
  · equiv_proc; stmt_inline*; equiv_auto
  · equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    equiv_auto; ec_prep; grind
  · equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    equiv_auto; ec_close
  stmt_inline*; equiv_auto; ec_prep; grind [Option.getD]

end
end MLKEM.Security.Specification.FO_TT
