import Zswap.Security.Specification.Gaudi.ExtendGlob
import Zswap.Security.Specification.FO_TT.Match.MatchHybrid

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
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0} with glob RA

variable [Countable ciphertext] [Countable pkey] [Countable skey]
attribute [local ec_random] kg_ll dplaintext_ll randd_ll dout_ll

variable [Countable randomness]
  [hA : Footprint.Restricted RA (RO.RO.m.footprint ⊔ Orclb1.bad.footprint ⊔
    RO.FRO.m.footprint ⊔ H_bad_.c.footprint)]

/-- FO_TT.ec 1388–1408. Multiplication by a nonnegative qV works
also for zero. The guard variables are private to the instrumented game. -/
theorem G0_G1_1 (mem : VariableAssignment)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ])
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ Hybrid0.Ln(Orclb,G0).main () @ &mem : §res ] ≤
    Pr[ Hybrid0.Rn(Orclb,G0).main () @ &mem : §res ] +
      (qV : ℝ) * Pr[ H_bad_(Hybrid0.HybGame(G0,Orclb,Hybrid0.R(Orclb1))).main () @ &mem :
        §Orclb1.bad ] := by
  -- EC: have -> := G0_G1 &m A_count A_ll.
  rw [G0_G1 mem A_count A_ll]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast ge0_qV)
  apply sub_le_iff_le_add'.mpr
  letI hGlob : Module.ECGlob G0 (RA ⊔
      (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
        (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ (Gm.log.footprint ⊔
          (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint)))))))) :=
    extendGlob A G0 (by fp_finite) fvP_G0
  letI hR : Footprint.Restricted (RA ⊔
      (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
        (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ (Gm.log.footprint ⊔
          (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint)))))))) (RO.RO.m.footprint ⊔ Orclb1.bad.footprint ⊔
      RO.FRO.m.footprint ⊔ H_bad_.c.footprint) :=
    ⟨hA.finite.sup (by fp_finite), sup_le hA.restr (by fp_disjoint)⟩
  letI : Module.Declared G0 (RO.RO.m.footprint ⊔ Orclb1.bad.footprint ⊔ RO.FRO.m.footprint ⊔
      H_bad_.c.footprint) := ⟨hGlob.finite, hGlob.le.trans hR.restr⟩
  refine hyb_bad G0 (RB := RA ⊔
      (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
        (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ (Gm.log.footprint ⊔
          (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint)))))))) mem ?_ ?_
  · -- EC: apply (A_ll (<:CountH(G0(Ob, HybOrcl(Ob, O)).H)) ...); islossless.
    intro Ob0 _ O _ oll leak ll rr
    islossless
    all_goals try assumption
    apply @A_ll _ ⟨by fp_finite,by fp_disjoint⟩ _ ⟨by fp_finite,by fp_disjoint⟩
    all_goals islossless
    all_goals assumption
  · have h : Footprint.Restricted RA (Hybrid0.HybOrcl.l.footprint ⊔
      Hybrid0.HybOrcl.l0.footprint) := inferInstance
    exact ⟨hR.finite, sup_le h.restr (by fp_disjoint)⟩

theorem OW_PCVA_bad (mem : VariableAssignment)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ])
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ Hybrid0.Rn(Orclb,G0).main () @ &mem : §res ] +
      (qV : ℝ) * Pr[ H_bad_(Hybrid0.HybGame(G0,Orclb,Hybrid0.R(Orclb1))).main () @ &mem :
        §Orclb1.bad ] := by
  apply le_trans (OW_PCVA_G_PCO2 mem)
  rw [G_PCO2_G0 mem]
  exact G0_G1_1 mem A_count A_ll

end
end Zswap.Security.Specification.FO_TT
