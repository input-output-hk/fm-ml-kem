import MLKEM.Security.Specification.FO_TT.Validity.CiphertextLog

/-! FO_TT.ec, lines 1237–1262. G0 uses the hybrid's left oracle on
a ciphertext whose decryption is neither logged nor the challenge.
Inlining that call allows direct coupling to the TT oracle draw. -/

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
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0}

theorem cvo_agree :
    equiv[ G.O(PCO2(RO.RO.asRO),RO.RO.asRO).cvo (c) ~
      CountO(G0.O(Orclb,Hybrid0.OrclCount(Hybrid0.L(Orclb)))).cvo (c) :
      ={arg} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m} ∧
        incl §Gm.log{2} §RO.RO.m{2} ∧ FMap.get §RO.RO.m{2} §Gm.m{2} = some §Gm.r{2} ==>
      ={res} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m} ∧
        incl §Gm.log{2} §RO.RO.m{2} ∧ FMap.get §RO.RO.m{2} §Gm.m{2} = some §Gm.r{2} ] := by
  · -- EC: proc. inline TT(RO.RO).dec; inline{2} 1; wp; sp; if => //.
    equiv_proc; stmt_inline{1} 0; stmt_inline{2} 0; stmt_wp; stmt_sp
    stmt_if
    · ec_auto
    · stmt_sp; stmt_if
      · ec_auto
      · -- EC: if{2}; 1 : by inline *; auto => /> /#.
        stmt_if{2}
        · stmt_inline*; ec_auto; ec_prep
          refine ⟨(is_lossless_iff_expected _).mp randd_ll, ?_⟩
          unfold incl at *
          grind [FMap.domE]
        · stmt_if{2}
          · stmt_inline*; ec_auto; ec_prep
            refine ⟨(is_lossless_iff_expected _).mp randd_ll, ?_⟩
            grind [oget,FMap.domE]
          · -- EC: by wp; call RO_get; auto => /> /#.
            stmt_inline*; stmt_wp; equiv_rnd
            simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
            ec_auto; ec_prep
            unfold incl at *
            grind [FMap.get_setE,FMap.domE]
      · ec_auto
    · ec_auto

theorem pco_agree :
    equiv[ G.O(PCO2(RO.RO.asRO),RO.RO.asRO).pco (m,c) ~
      CountO(G0.O(Orclb,Hybrid0.OrclCount(Hybrid0.L(Orclb)))).pco (m,c) :
      ={arg} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m} ∧
        incl §Gm.log{2} §RO.RO.m{2} ∧ FMap.get §RO.RO.m{2} §Gm.m{2} = some §Gm.r{2} ==>
      ={res} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m} ∧
        incl §Gm.log{2} §RO.RO.m{2} ∧ FMap.get §RO.RO.m{2} §Gm.m{2} = some §Gm.r{2} ] := by
  · -- EC: by wp; call RO_H_get; wp; skip => /> /#.
    equiv_proc; stmt_inline{2} 0; stmt_wp; equiv_call RO_H_get
    ec_auto; intros; simp only [ite_self]; grind

variable [Countable ciphertext]
-- Expand the counted game and couple the three oracle callbacks.
theorem G_PCO2_G0 (mem : VariableAssignment) :
    Pr[ G(A,PCO2(RO.RO.asRO),RO.RO.asRO).distinguish () @ &mem : §res ] =
    Pr[ Hybrid0.Ln(Orclb,G0).main () @ &mem : §res ] := by
  -- EC: byequiv ( : ={glob A} ==> ={res}) => //. proc; inline{2} 2; wp.
  byequiv (_ : ={glob A} ==> ={res})
  equiv_proc
  stmt_inline{2} 1
  stmt_wp
  equiv_call (_ : ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m} ∧
    incl §Gm.log{2} §RO.RO.m{2} ∧ FMap.get §RO.RO.m{2} §Gm.m{2} = some §Gm.r{2})
  · exact cvo_agree
  · exact pco_agree
  · -- EC: by proc *; inline{2} 1; wp; call RO_H_get; auto.
    simp only [POracle.get.mk_simp]
    equiv_proc_to_stmt; stmt_inline{2} 0; stmt_wp; equiv_call RO_H_get
    ec_auto
  -- EC: inline{2} 7; wp. inline *. rcondt{2} 3; 1: by auto.
  stmt_inline*
  stmt_rcondt{2} 3
  · intro σ; ec_auto
  stmt_rcondf{2} 11
  · intro σ; ec_auto
  stmt_wp; equiv_rnd
  simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
  ec_auto; ec_prep
  simp [oget,FMap.mem_empty,incl]; grind
end
end MLKEM.Security.Specification.FO_TT
