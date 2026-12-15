import Zswap.Security.Specification.FO_TT.Recovery.ChallengeGame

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
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc}


variable [Countable ciphertext]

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
  -- The inlined initialization is deterministic and commutes by ec_auto.
  equiv_call (_ : ={RO.RO.m, PKEROM.OW_PCVA.cc, O_AdvOW.pk} ∧
    §PKEROM.OW_PCVA.cc{1} = §Base.OW_CPA.cc{2})
  · equiv_proc; stmt_inline*; ec_auto
  · equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
    ec_auto; ec_prep; grind
  · equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
    ec_auto; ec_prep
  stmt_inline*; ec_auto; ec_prep; grind [Option.getD]

end
end Zswap.Security.Specification.FO_TT
