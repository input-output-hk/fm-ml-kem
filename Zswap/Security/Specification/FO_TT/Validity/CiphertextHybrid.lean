import Zswap.Security.Specification.Gaudi.ExtendGlob
import Zswap.Security.Specification.FO_TT.Validity.CiphertextCount
import Zswap.Security.Specification.FO_TT.Validity.CiphertextValidity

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
/-- FO_TT.ec 1265–1306. Gaudi needs a bound on the state of the
constructed adversary and countable game types for the hybrid theorem. -/
theorem G0_G1 (mem : VariableAssignment)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ])
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ Hybrid0.Ln(Orclb,G0).main () @ &mem : §res ] =
    Pr[ Hybrid0.Rn(Orclb,G0).main () @ &mem : §res ] +
      (qV : ℝ) * (Pr[ Hybrid0.HybGame(G0,Orclb,Hybrid0.L(Orclb)).main () @ &mem : §res ] -
        Pr[ Hybrid0.HybGame(G0,Orclb,Hybrid0.R(Orclb)).main () @ &mem : §res ]) := by
  apply sub_eq_iff_eq_add'.mp
  letI : Module.Declared Orclb (Hybrid0.Count.c.footprint ⊔ Hybrid0.HybOrcl.l.footprint ⊔
      Hybrid0.HybOrcl.l0.footprint) := ⟨by fp_finite, by fp_disjoint⟩
  have hA : Footprint.Restricted RA (Hybrid0.Count.c.footprint ⊔ Hybrid0.HybOrcl.l.footprint ⊔
      Hybrid0.HybOrcl.l0.footprint ⊔ (FVP.fvP Orclb).glob) := inferInstance
  letI hGlob : Module.ECGlob G0 (RA ⊔
      (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
        (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ (Gm.log.footprint ⊔
          (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint)))))))) :=
    extendGlob A G0 (by fp_finite) fvP_G0
  letI hR : Footprint.Restricted (RA ⊔
      (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
        (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ (Gm.log.footprint ⊔
          (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint)))))))) (Hybrid0.Count.c.footprint ⊔ Hybrid0.HybOrcl.l.footprint ⊔
      Hybrid0.HybOrcl.l0.footprint ⊔ (FVP.fvP Orclb).glob) := ⟨hA.finite.sup (by fp_finite), sup_le hA.restr (by fp_disjoint)⟩
  letI : Module.Declared G0 (Hybrid0.Count.c.footprint ⊔ Hybrid0.HybOrcl.l.footprint ⊔
      Hybrid0.HybOrcl.l0.footprint ⊔ (FVP.fvP Orclb).glob) :=
    ⟨hGlob.finite, hGlob.le.trans hR.restr⟩
  -- EC: have /= /# := Hybrid_restr Orclb G0 _ _ _ _ _ &m (fun _ _ _ r => r).
  refine Hybrid0.Hybrid_restr Orclb G0 (RA := RA ⊔
      (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
        (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ (Gm.log.footprint ⊔
          (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint)))))))) mem (fun _ _ r => r) ?_ ?_ ?_ ?_ ?_
  · -- EC: by islossless.
    islossless
  · islossless
  · islossless
  · -- EC: move=> Ob0 LR orcl_ll leaks_ll orclL_ll orclR_ll.
    intro Ob0 _ O _ oll leak ll rr
    islossless
    all_goals try assumption
    apply @A_ll _ ⟨by fp_finite,by fp_disjoint⟩ _ ⟨by fp_finite,by fp_disjoint⟩
    all_goals islossless
    all_goals assumption
  · exact G0_calls A_count

variable [Countable randomness]

theorem OW_PCVA_G1 (mem : VariableAssignment)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ])
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ Hybrid0.Rn(Orclb,G0).main () @ &mem : §res ] +
      (qV : ℝ) * (Pr[ Hybrid0.HybGame(G0,Orclb,Hybrid0.L(Orclb)).main () @ &mem : §res ] -
        Pr[ Hybrid0.HybGame(G0,Orclb,Hybrid0.R(Orclb)).main () @ &mem : §res ]) := by
  rw [← G0_G1 mem A_count A_ll, ← G_PCO2_G0 mem]
  exact OW_PCVA_G_PCO2 mem

end
end Zswap.Security.Specification.FO_TT
