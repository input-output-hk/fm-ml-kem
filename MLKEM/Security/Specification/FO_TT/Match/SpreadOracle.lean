import MLKEM.Security.Specification.FO_TT.Match.Spread

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

/-- Before the selected query only the challenge can be in the oracle
without having been logged. This direction of eq_except suffices. -/
def covered (m : plaintext) (log ro : FMap plaintext randomness) : Prop :=
  ∀ x, x ≠ m → ¬ FMap.dom log x → ¬ FMap.dom ro x
section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -Orclb1.bad, -H_bad_.c}

theorem Orclb1_Orclb1'_Hget :
    equiv[ H(G0.RO(Orclb)).get (x) ~
      H(G0.RO(Orclb)).get (x) :
      ={arg} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m, Orclb1.bad,
          Gm.log, Gm.m, Gm.r, Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0} ∧
        §H_bad_.c{2} = (if §Hybrid0.HybOrcl.l0{2} < §Hybrid0.HybOrcl.l{2} then 1 else 0) ∧
        §PKEROM.OW_PCVA.sk{2} ∈ kg.support ∧
        (§Hybrid0.HybOrcl.l{2} ≤ §Hybrid0.HybOrcl.l0{2} →
          covered §Gm.m{2} §Gm.log{2} §RO.RO.m{2}) ==>
      ={res} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m, Orclb1.bad,
          Gm.log, Gm.m, Gm.r, Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0} ∧
        §H_bad_.c{2} = (if §Hybrid0.HybOrcl.l0{2} < §Hybrid0.HybOrcl.l{2} then 1 else 0) ∧
        §PKEROM.OW_PCVA.sk{2} ∈ kg.support ∧
        (§Hybrid0.HybOrcl.l{2} ≤ §Hybrid0.HybOrcl.l0{2} →
          covered §Gm.m{2} §Gm.log{2} §RO.RO.m{2}) ] := by
  -- EC: proc; if => //; inline *; wp.
  equiv_proc; stmt_inline*
  stmt_if
  · ec_progress
  · stmt_rcondf{1} 3
    · intro σ; hoare_auto
    stmt_rcondf{2} 3
    · intro σ; hoare_auto
    stmt_wp; equiv_rnd
    equiv_auto; ec_prep
    unfold covered at *
    refine ⟨by assumption, ?_⟩
    simp only [oget, Option.getD_some, FMap.mem_set]
    split_ifs <;> grind only [FMap.mem_set]
  · equiv_auto

theorem spread_pco :
    equiv[ CountO(G0.O(Orclb,Hybrid0.HybOrcl(Orclb,Hybrid0.R(Orclb1)))).pco (m,c) ~
      CountO(G0.O(Orclb,Hybrid0.HybOrcl(Orclb,Selected))).pco (m,c) :
      ={arg} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m, Orclb1.bad,
          Gm.log, Gm.m, Gm.r, Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0} ∧
        §H_bad_.c{2} = (if §Hybrid0.HybOrcl.l0{2} < §Hybrid0.HybOrcl.l{2} then 1 else 0) ∧
        §PKEROM.OW_PCVA.sk{2} ∈ kg.support ∧
        (§Hybrid0.HybOrcl.l{2} ≤ §Hybrid0.HybOrcl.l0{2} →
          covered §Gm.m{2} §Gm.log{2} §RO.RO.m{2}) ==>
      ={res} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m, Orclb1.bad,
          Gm.log, Gm.m, Gm.r, Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0} ∧
        §H_bad_.c{2} = (if §Hybrid0.HybOrcl.l0{2} < §Hybrid0.HybOrcl.l{2} then 1 else 0) ∧
        §PKEROM.OW_PCVA.sk{2} ∈ kg.support ∧
        (§Hybrid0.HybOrcl.l{2} ≤ §Hybrid0.HybOrcl.l0{2} →
          covered §Gm.m{2} §Gm.log{2} §RO.RO.m{2}) ] := by
  -- EC: inline{1} 1; inline{2} 1. by wp; call Orclb1_Orclb1'_Hget; wp.
  equiv_proc; stmt_inline{1} 0; stmt_inline{2} 0; stmt_wp
  equiv_call Orclb1_Orclb1'_Hget
  equiv_auto

-- Unfolding the validity and hybrid oracles produces nested conditional branches.
set_option maxHeartbeats 1400000 in
theorem spread_cvo :
    equiv[ CountO(G0.O(Orclb,Hybrid0.HybOrcl(Orclb,Hybrid0.R(Orclb1)))).cvo (c) ~
      CountO(G0.O(Orclb,Hybrid0.HybOrcl(Orclb,Selected))).cvo (c) :
      ={arg} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m, Orclb1.bad,
          Gm.log, Gm.m, Gm.r, Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0} ∧
        §H_bad_.c{2} = (if §Hybrid0.HybOrcl.l0{2} < §Hybrid0.HybOrcl.l{2} then 1 else 0) ∧
        §PKEROM.OW_PCVA.sk{2} ∈ kg.support ∧
        (§Hybrid0.HybOrcl.l{2} ≤ §Hybrid0.HybOrcl.l0{2} →
          covered §Gm.m{2} §Gm.log{2} §RO.RO.m{2}) ==>
      ={res} ∧ ={glob A} ∧ ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m, Orclb1.bad,
          Gm.log, Gm.m, Gm.r, Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0} ∧
        §H_bad_.c{2} = (if §Hybrid0.HybOrcl.l0{2} < §Hybrid0.HybOrcl.l{2} then 1 else 0) ∧
        §PKEROM.OW_PCVA.sk{2} ∈ kg.support ∧
        (§Hybrid0.HybOrcl.l{2} ≤ §Hybrid0.HybOrcl.l0{2} →
          covered §Gm.m{2} §Gm.log{2} §RO.RO.m{2}) ] := by
  -- EC: proc; wp; inline{1} 1; inline{2} 1; sp; wp.
  equiv_proc; stmt_inline*; stmt_sp; stmt_wp
  stmt_if
  · ec_progress
  · stmt_sp; stmt_if
    · ec_progress
    · stmt_if
      · ec_progress
      · equiv_auto
      · stmt_if
        · ec_progress
        · equiv_auto
        · stmt_sp; stmt_wp; stmt_if
          · ec_progress
          · stmt_wp; equiv_rnd
            equiv_auto; ec_prep
            unfold covered at *
            grind [oget,FMap.get_setE,FMap.domE]
          · stmt_if
            · ec_progress
            · -- EC: inline *; rcondt{1} ^if; ... rcondt{2} ^if; auto.
              stmt_sp; stmt_wp
              stmt_rcondt{2} 1
              · intro σ; hoare_auto; ec_progress
              stmt_wp; equiv_rnd
              equiv_auto; ec_prep
              unfold covered at *
              grind [oget,FMap.get_setE,FMap.domE]
            · equiv_auto; ec_progress
    · equiv_auto
  · equiv_auto

end
end MLKEM.Security.Specification.FO_TT
