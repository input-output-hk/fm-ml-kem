import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeGame

import MLKEM.Security.Specification.Gaudi.UptoLeft

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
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
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk} with glob RA


variable [Countable ciphertext]
attribute [local ec_random] kg_ll dplaintext_ll randd_ll dout_ll

-- The up-to-bad coupling generates three sets of oracle obligations.
set_option maxHeartbeats 1500000 in
theorem G2_G3 (mem : VariableAssignment)
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ G2.main () @ &mem : §res ] ≤
    Pr[ G3(A).main () @ &mem : §res ] +
      Pr[ G3(A).main () @ &mem :
        dec (§PKEROM.OW_PCVA.sk).2 §PKEROM.OW_PCVA.cc = some §Gm.m ∧
        FMap.dom §RO.RO.m §Gm.m ] := by
  -- EC: byequiv => //; proc; wp.
  byequiv
  equiv_proc; stmt_wp
  equiv_call (_ : FMap.dom §RO.RO.m §Gm.m,
    ={Gm.m, PKEROM.OW_PCVA.cc, PKEROM.OW_PCVA.sk} ∧
        incl §RO.RO.m{2} §RO.RO.m{1} ∧
        covered §Gm.m{2} §RO.RO.m{2} §RO.RO.m{1} ∧
        (§PKEROM.OW_PCVA.sk{1}).1 = §O_AdvOW.pk{2} ∧ §RO.RO.m{2} = §Gm.log{1}, ={Gm.m, PKEROM.OW_PCVA.cc, PKEROM.OW_PCVA.sk})
  case ll => exact A_ll
  case oracle =>
    equiv_proc; stmt_inline*; ec_auto; auto_prep; grind
  case oracle =>
    -- EC: by proc; inline{1} 1; inline{2} 1; wp; call G2_G3_H; auto => /> /#.
    equiv_proc; stmt_inline{1} 0; stmt_inline{2} 0; stmt_wp
    -- Inlining exposes the concrete get on the right, while the lemma uses its RO_T view.
    have get_eq : RO.RO.asRO.get = RO.RO.get := by
      simp only [RO.RO.asRO, PROM.FullRO.RO.asRO, PROM.FullRO.RO_T.get.mk_simp,
        PROM.FullRO.RO, PROM.FullRO.ROmap.get.mk_simp]
    have h := G2_G3_H
    rw [get_eq] at h
    equiv_call h; ec_auto; intros; grind
  case oracle =>
    -- EC: by proc; wp; call G2_G3_H; auto.
    equiv_proc; stmt_wp; equiv_call G2_G3_H; ec_auto; intros; grind
  case pre =>
    stmt_inline*
    stmt_wp; equiv_rnd
    ec_auto; auto_prep; simp [oget,FMap.mem_empty,incl,covered,FMap.mem_set]; grind
  all_goals try (solve | islossless)
  -- EC: by move=> *; islossless. Keep the read-only key and
  -- challenge explicitly, including on the executions after bad.
  case left =>
    upto_left_oracles
    all_goals hoare_proc; stmt_inline*; ec_auto
  all_goals phoare_conseq (by islossless) (by
    hoare_proc; stmt_inline*; ec_auto <;> intros <;> grind [FMap.mem_set])

end
end MLKEM.Security.Specification.FO_TT
