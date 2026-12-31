import MLKEM.Security.Specification.FO_TT.Validity.CiphertextLog

/-! FO_TT.ec, lines 1237–1262. G0 uses the hybrid's left oracle on
a ciphertext whose decryption is neither logged nor the challenge.
Inlining that call allows direct coupling to the TT oracle draw. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0}

variable [Countable ciphertext]
-- Expand the counted game and couple the three oracle callbacks.
set_option maxHeartbeats 800000 in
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
  · -- EC: proc. inline TT(RO.RO).dec; inline{2} 1; wp; sp; if => //.
    equiv_proc; stmt_inline{1} 0; stmt_inline{2} 0; stmt_wp; stmt_sp
    stmt_if
    · ec_progress
    · stmt_sp; stmt_if
      · ec_progress
      · -- EC: if{2}; 1 : by inline *; auto => /> /#.
        stmt_if{2}
        · stmt_inline*; equiv_auto; ec_prep
          refine ⟨(is_lossless_iff_expected _).mp randd_ll, ?_⟩
          unfold incl at *
          grind only [FMap.domE]
        · stmt_if{2}
          · stmt_inline*; equiv_auto; ec_prep
            refine ⟨(is_lossless_iff_expected _).mp randd_ll, ?_⟩
            grind [oget,FMap.domE]
          · -- EC: by wp; call RO_get; auto => /> /#.
            stmt_inline*; stmt_wp; equiv_rnd
            equiv_auto; ec_prep
            unfold incl at *
            split_ifs <;> grind only [FMap.get_setE, FMap.domE]
      · equiv_auto
    · equiv_auto
  · -- EC: by wp; call RO_H_get; wp; skip => /> /#.
    equiv_proc; stmt_inline{2} 0; stmt_wp; equiv_call RO_H_get
    equiv_auto; intros; simp only [ite_self]; grind
  · -- EC: by proc *; inline{2} 1; wp; call RO_H_get; auto.
    simp only [POracle.get.mk_simp]
    equiv_proc_to_stmt; stmt_inline{2} 0; stmt_wp; equiv_call RO_H_get
    equiv_auto
  -- EC: inline{2} 7; wp. inline *. rcondt{2} 3; 1: by auto.
  stmt_inline*
  stmt_rcondt{2} 3
  · intro σ; hoare_auto
  stmt_rcondf{2} 11
  · intro σ; hoare_auto
  stmt_wp; equiv_rnd
  equiv_auto; ec_prep
  simp [oget,FMap.mem_empty,incl]; grind
end
end MLKEM.Security.Specification.FO_TT
