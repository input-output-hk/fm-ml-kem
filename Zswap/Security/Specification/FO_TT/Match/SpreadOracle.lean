import Zswap.Security.Specification.FO_TT.Match.Spread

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
  · ec_auto
  · stmt_rcondf{1} 3
    · intro σ; ec_auto
    stmt_rcondf{2} 3
    · intro σ; ec_auto
    stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
    ec_auto; ec_prep
    unfold covered at *
    grind [oget,FMap.mem_set,FMap.domE,FMap.get_setE]
  · ec_auto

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
  ec_auto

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
  · ec_auto
  · stmt_sp; stmt_if
    · ec_auto
    · stmt_if
      · ec_auto
      · ec_auto
      · stmt_if
        · ec_auto
        · ec_auto
        · stmt_sp; stmt_wp; stmt_if
          · ec_auto
          · stmt_wp; equiv_rnd
            simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
            ec_auto; ec_progress
          · stmt_if
            · ec_auto
            · -- EC: inline *; rcondt{1} ^if; ... rcondt{2} ^if; auto.
              stmt_sp; stmt_wp
              stmt_rcondt{2} 1
              · intro σ; ec_auto; ec_progress
              stmt_wp; equiv_rnd
              simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
              ec_auto; ec_prep
              unfold covered at *
              grind [oget,FMap.get_setE,FMap.domE]
            · ec_auto; ec_progress
    · ec_auto
  · ec_auto

end
end Zswap.Security.Specification.FO_TT
