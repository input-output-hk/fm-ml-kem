import Zswap.Security.Specification.FO_TT.Recovery.ChallengeGame

import Zswap.Security.Specification.Gaudi.UptoLeft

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


theorem G2_G3_H_raw :
    equiv[ H(RO.RO.asRO).get (x) ~ RO.RO.get (x) :
      ¬ FMap.dom §RO.RO.m{2} §Gm.m{2} ∧ ={arg} ∧ ={Gm.m, PKEROM.OW_PCVA.cc, PKEROM.OW_PCVA.sk} ∧
        incl §RO.RO.m{2} §RO.RO.m{1} ∧
        covered §Gm.m{2} §RO.RO.m{2} §RO.RO.m{1} ∧
        (§PKEROM.OW_PCVA.sk{1}).1 = §O_AdvOW.pk{2} ∧ §RO.RO.m{2} = §Gm.log{1} ==>
      (¬ FMap.dom §RO.RO.m{2} §Gm.m{2} → ={res} ∧ ={Gm.m, PKEROM.OW_PCVA.cc, PKEROM.OW_PCVA.sk} ∧
        incl §RO.RO.m{2} §RO.RO.m{1} ∧
        covered §Gm.m{2} §RO.RO.m{2} §RO.RO.m{1} ∧
        (§PKEROM.OW_PCVA.sk{1}).1 = §O_AdvOW.pk{2} ∧ §RO.RO.m{2} = §Gm.log{1}) ] := by
  -- EC: proc; inline *; wp; sp; if{1}; auto => /> ...
  equiv_proc; stmt_inline*; stmt_if{1}
  · ec_auto; ec_prep
    unfold covered incl at *
    grind [oget,FMap.get_setE,FMap.mem_set,FMap.domE]
  · ec_auto; ec_prep
    refine ⟨(is_lossless_iff_expected _).mp randd_ll, ?_⟩
    unfold covered incl at *
    grind [oget,FMap.get_setE,FMap.mem_set,FMap.domE]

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
    equiv_proc; stmt_inline*; ec_auto; intros
    simp (disch := fp_disjoint) only [ite_self, touched_set_of_le_compl,
      apply_ite (FVP.fvP A).touched_getter.get]
    grind
  case oracle =>
    equiv_proc; stmt_inline{1} 0; stmt_inline{2} 0; stmt_wp
    equiv_call G2_G3_H_raw; ec_auto; intros; grind
  case oracle =>
    equiv_proc; stmt_wp; equiv_call G2_G3_H; ec_auto; intros; grind
  case pre =>
    stmt_inline*
    stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
    ec_auto; ec_prep; simp [oget,FMap.mem_empty,incl,covered,FMap.mem_set]; grind
  all_goals try (solve | islossless)
  -- EC: by move=> *; islossless. Keep the read-only key and
  -- challenge explicitly, including on the executions after bad.
  case left =>
    upto_left_oracles
    all_goals hoare_proc; stmt_inline*; ec_auto
  all_goals apply phoareProc_eq_one_of_hoare_lossless (by islossless)
  all_goals hoare_proc; stmt_inline*; ec_auto <;> intros <;> grind [FMap.mem_set]

end
end Zswap.Security.Specification.FO_TT
