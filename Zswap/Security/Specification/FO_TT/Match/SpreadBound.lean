import Zswap.Security.Specification.FO_TT.Match.SpreadOracle
import Zswap.Security.Specification.FO_TT.Match.SpreadHybrid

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
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -Orclb1.bad, -H_bad_.c} with glob RA


variable [Countable ciphertext]
-- The coupling inlines both key generations and both hybrid games.
set_option maxHeartbeats 1300000 in
theorem H_bad_Orclb1' (mem : VariableAssignment) :
    Pr[ H_bad_(Hybrid0.HybGame(G0,Orclb,Hybrid0.R(Orclb1))).main () @ &mem : §Orclb1.bad ] =
    Pr[ H_bad_(Hybrid0.HybGame(G0,Orclb,Selected)).main () @ &mem :
      §Orclb1.bad ∧ §H_bad_.c ≤ 1 ] := by
  -- EC: byequiv => //; proc. inline{1} 3; inline{2} 3. inline{1} 5; inline{2} 5.
  byequiv (_ : ={glob A} ==> ={Orclb1.bad} ∧ §H_bad_.c{2} ≤ 1)
  equiv_proc
  stmt_inline{1} 0; stmt_inline{2} 0
  stmt_inline{1} 0; stmt_inline{2} 0
  stmt_wp
  equiv_call (_ : ={PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, RO.RO.m, Orclb1.bad,
          Gm.log, Gm.m, Gm.r, Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0} ∧
        §H_bad_.c{2} = (if §Hybrid0.HybOrcl.l0{2} < §Hybrid0.HybOrcl.l{2} then 1 else 0) ∧
        §PKEROM.OW_PCVA.sk{2} ∈ kg.support ∧
        (§Hybrid0.HybOrcl.l{2} ≤ §Hybrid0.HybOrcl.l0{2} →
          covered §Gm.m{2} §Gm.log{2} §RO.RO.m{2}))
  · exact spread_cvo
  · exact spread_pco
  · -- EC: by proc; wp; call Orclb1_Orclb1'_Hget.
    equiv_proc; stmt_wp; equiv_call Orclb1_Orclb1'_Hget; ec_auto
  -- EC: inline *. rcondt{1} 6; 1: by auto.
  stmt_inline*
  stmt_rcondt{1} 6
  · intro σ; ec_auto
  stmt_rcondt{2} 6
  · intro σ; ec_auto
  -- EC: rcondf{1} ^if; 1: by auto. rcondf{2} ^if; 1: by auto.
  stmt_rcondf{1} 14
  · intro σ; ec_auto
  stmt_rcondf{2} 14
  · intro σ; ec_auto
  stmt_wp; equiv_rnd
  simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
  ec_auto; ec_prep
  rename_i h i hi k hk m hm hr
  have hi0 := ((supp_dinter _ _ _).mp hi).1
  refine ⟨⟨h, by simp [not_lt.mpr hi0], hk, ?_⟩, ?_⟩
  · simp [oget,covered,FMap.mem_empty,FMap.mem_set]
  · grind

variable [Countable randomness] [Countable pkey] [Countable skey]

/-- FO_TT.ec 1517–1536. Cost of replacing validity on unknown plaintexts
by rejection, under the base encryption spread bound. -/
theorem OW_PCVA_gamma (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ])
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ Hybrid0.Rn(Orclb,G0).main () @ &mem : §res ] +
      (qV : ℝ) * gamma := by
  -- EC: move: (G0_G1_1 &m A_count A_ll) (H_bad_Orclb1' &m) (H_bad_gamma_spread &m _ gs_ok) ge0_qV.
  letI := Footprint.Restricted.glob_declared A (S := RO.RO.m.footprint ⊔ Orclb1.bad.footprint ⊔
    RO.FRO.m.footprint ⊔ H_bad_.c.footprint)
  refine (OW_PCVA_bad mem A_count A_ll).trans ?_
  rw [H_bad_Orclb1' mem]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (H_bad_gamma_spread mem gamma gs)
    (by exact_mod_cast ge0_qV)) _

end
end Zswap.Security.Specification.FO_TT
