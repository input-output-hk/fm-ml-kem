import MLKEM.Security.Specification.Instantiation.Generators.MLWETrials

/-! The seven concrete adversaries must leave the noise PRF and RF private.
ROWq occurs only in the premises of the source theorem. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC MLKEM.Security.Specification.Formosa
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

section
declare module A <: KEMROM.CCA_ADV {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu,
  -KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar, -KEMROM.CCA.sk, -KEMROM.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.FRO.m, -RO2.RO.m} with glob RA

variable [hu : Footprint.Restricted RA (
    KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔ RO1.RO.m.footprint ⊔
    RO1.FRO.m.footprint ⊔ RO2.RO.m.footprint ⊔ J.PRF.k.footprint ⊔ J.RF.m.footprint ⊔
    FunRO.f.footprint ⊔ UU2.lD.footprint ⊔ H1.bad.footprint ⊔ H2.merr.footprint ⊔
    H2.invert.footprint ⊔ H2.mtgt.footprint ⊔ CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint ⊔
    T.PKEROM.OW_PCVA.sk.footprint ⊔ T.PKEROM.OW_PCVA.cc.footprint ⊔ H2BOWMod.crd.footprint ⊔
    H2BOWMod.mf.footprint)]
  [ht : Footprint.Restricted RA (
    T.RO.RO.m.footprint ⊔ T.RO.FRO.m.footprint ⊔ T.PKEROM.OW_PCVA.sk.footprint ⊔
    T.PKEROM.OW_PCVA.cc.footprint ⊔ T.CountO.c_h.footprint ⊔ T.CountO.c_cvo.footprint ⊔
    T.CountO.c_pco.footprint ⊔ T.Gm.m.footprint ⊔ T.Gm.r.footprint ⊔ T.Gm.log.footprint ⊔
    T.Gm.bad_corr.footprint ⊔ T.Hybrid0.Count.c.footprint ⊔ T.Hybrid0.HybOrcl.l.footprint ⊔
    T.Hybrid0.HybOrcl.l0.footprint ⊔ T.O_AdvOW.pk.footprint ⊔ T.Base.OW_CPA.pk.footprint ⊔
    T.Base.OW_CPA.sk.footprint ⊔ T.Base.OW_CPA.m.footprint ⊔ T.Base.OW_CPA.m'.footprint ⊔
    T.Base.OW_CPA.cc.footprint ⊔ T.Orclb1.bad.footprint ⊔ T.H_bad_.c.footprint ⊔
    T.Base.OWL_CPA.pk.footprint ⊔ T.Base.OWL_CPA.sk.footprint ⊔ T.Base.OWL_CPA.m.footprint ⊔
    T.Base.OWL_CPA.cc.footprint ⊔ T.Base.OWL_CPA.l.footprint ⊔ T.Base.OWvsIND.Bowl.m0.footprint ⊔
    T.Base.OWvsIND.Bowl.m1.footprint ⊔ T.Base.OWvsIND.Bowl.pk.footprint ⊔
    T.Base.OWvsIND.Bowl.l.footprint ⊔ T.Base.BOWp.m''.footprint ⊔ T.CO1.pk.footprint ⊔
    T.CO1.sk.footprint ⊔ T.CO1.counter.footprint ⊔ T.CO1.i.footprint ⊔ T.CO1.queried.footprint ⊔
    T.CO1.bad.footprint)]

variable [hm : Footprint.Restricted RA (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint)]
variable [Countable ciphertext]
attribute [local fp_bound] T.fvP_AdvOW T.fvP_AdvOWL_query T.fvP_BasePKE T.fvP_AdvCorr
include hu in
private theorem adapter_noise : Module.Declared B1x2 (
    KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔ RO1.RO.m.footprint ⊔
    RO1.FRO.m.footprint ⊔ RO2.RO.m.footprint ⊔ J.PRF.k.footprint ⊔ J.RF.m.footprint ⊔
    FunRO.f.footprint ⊔ UU2.lD.footprint ⊔ H1.bad.footprint ⊔ H2.merr.footprint ⊔
    H2.invert.footprint ⊔ H2.mtgt.footprint ⊔ CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint ⊔
    T.PKEROM.OW_PCVA.sk.footprint ⊔ T.PKEROM.OW_PCVA.cc.footprint ⊔ H2BOWMod.crd.footprint ⊔
    H2BOWMod.mf.footprint) :=
  ⟨by fp_finite, fvP_B1x2.trans (sup_le ((Module.ECGlob.le (A := A) (R := RA)).trans hu.restr) (by fp_disjoint))⟩
attribute [local instance] adapter_noise

set_option maxHeartbeats 600000 in
@[fp_bound] theorem fvP_AdvOW_query_outer : FVP.fvP T.AdvOW_query ≤
    (T.O_AdvOW.pk.footprint ⊔ (T.PKEROM.OW_PCVA.cc.footprint ⊔ (T.RO.RO.m.footprint ⊔
      (T.CountO.c_h.footprint ⊔ (T.CountO.c_cvo.footprint ⊔ T.CountO.c_pco.footprint))))) := by
  fp_module_using [T.fvP_AdvH, T.fvP_AdvV] (Lens.pair T.O_AdvOW.pk
    (Lens.pair T.PKEROM.OW_PCVA.cc (Lens.pair T.RO.RO.m
      (Lens.pair T.CountO.c_h (Lens.pair T.CountO.c_cvo T.CountO.c_pco)))))

noncomputable abbrev ROWq : T.Base.CORR_ADV :=
  T.Base.BOWp(T.BasePKE,T.AdvOW_query(K_BUUOWMod))

section
variable (slots : String) {n : ℕ} {R seed : Type} [Inhabited R] [Inhabited seed]
  [hc : Footprint.Restricted RA ((@MLWE_PKE_Hash.Coins.kg n R seed _ _ slots).footprint ⊔
    (@MLWE_PKE_Hash.Coins.enc n R _ slots).footprint ⊔
    (@MLWE_PKE_Hash.CB.n1 R _ slots).footprint ⊔
    (@MLWE_PKE_Hash.CB.n2 R _ slots).footprint)]
include hc
theorem ROWq_declared : Module.Declared ROWq ((@MLWE_PKE_Hash.Coins.kg n R seed _ _ slots).footprint ⊔
    (@MLWE_PKE_Hash.Coins.enc n R _ slots).footprint ⊔
    (@MLWE_PKE_Hash.CB.n1 R _ slots).footprint ⊔
    (@MLWE_PKE_Hash.CB.n2 R _ slots).footprint) := by
  unfold ROWq K_BUUOWMod
  have ag : Module.ECGlob A RA := inferInstance
  have ha := ag.le.trans hc.restr
  exact ⟨by fp_finite,by fp_disjoint⟩

end

include hm
theorem ROWq_noise : Module.Declared ROWq (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  unfold ROWq K_BUUOWMod
  have ag : Module.ECGlob A RA := inferInstance
  have ha := ag.le.trans hm.restr
  exact ⟨by fp_finite,by fp_disjoint⟩

theorem RIND_noise : Module.Declared RIND (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  unfold RIND K_BUUOWMod
  have ag : Module.ECGlob A RA := inferInstance
  have ha := ag.le.trans hm.restr
  exact ⟨by fp_finite,by fp_disjoint⟩

theorem ROWLq_noise : Module.Declared ROWLq (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  unfold ROWLq K_BUUOWMod
  have ag : Module.ECGlob A RA := inferInstance
  have ha := ag.le.trans hm.restr
  exact ⟨by fp_finite,by fp_disjoint⟩

theorem RC_noise : Module.Declared RC (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  unfold RC K_BUUC
  have ag : Module.ECGlob A RA := inferInstance
  have ha := ag.le.trans hm.restr
  exact ⟨by fp_finite,by fp_disjoint⟩

theorem RCI_noise : Module.Declared RCI (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  unfold RCI K_BUUCI
  have ag : Module.ECGlob A RA := inferInstance
  have ha := ag.le.trans hm.restr
  exact ⟨by fp_finite,by fp_disjoint⟩

theorem RCorr_noise : Module.Declared RCorr (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  have ag' : Module.ECGlob A RA := inferInstance
  have hh := ag'.le.trans ht.restr
  haveI : Module.Declared K_BUUOWMod (
    T.RO.RO.m.footprint ⊔ T.RO.FRO.m.footprint ⊔ T.PKEROM.OW_PCVA.sk.footprint ⊔
    T.PKEROM.OW_PCVA.cc.footprint ⊔ T.CountO.c_h.footprint ⊔ T.CountO.c_cvo.footprint ⊔
    T.CountO.c_pco.footprint ⊔ T.Gm.m.footprint ⊔ T.Gm.r.footprint ⊔ T.Gm.log.footprint ⊔
    T.Gm.bad_corr.footprint ⊔ T.Hybrid0.Count.c.footprint ⊔ T.Hybrid0.HybOrcl.l.footprint ⊔
    T.Hybrid0.HybOrcl.l0.footprint ⊔ T.O_AdvOW.pk.footprint ⊔ T.Base.OW_CPA.pk.footprint ⊔
    T.Base.OW_CPA.sk.footprint ⊔ T.Base.OW_CPA.m.footprint ⊔ T.Base.OW_CPA.m'.footprint ⊔
    T.Base.OW_CPA.cc.footprint ⊔ T.Orclb1.bad.footprint ⊔ T.H_bad_.c.footprint ⊔
    T.Base.OWL_CPA.pk.footprint ⊔ T.Base.OWL_CPA.sk.footprint ⊔ T.Base.OWL_CPA.m.footprint ⊔
    T.Base.OWL_CPA.cc.footprint ⊔ T.Base.OWL_CPA.l.footprint ⊔ T.Base.OWvsIND.Bowl.m0.footprint ⊔
    T.Base.OWvsIND.Bowl.m1.footprint ⊔ T.Base.OWvsIND.Bowl.pk.footprint ⊔
    T.Base.OWvsIND.Bowl.l.footprint ⊔ T.Base.BOWp.m''.footprint ⊔ T.CO1.pk.footprint ⊔
    T.CO1.sk.footprint ⊔ T.CO1.counter.footprint ⊔ T.CO1.i.footprint ⊔ T.CO1.queried.footprint ⊔
    T.CO1.bad.footprint) := by
    unfold K_BUUOWMod
    exact ⟨by fp_finite,by fp_disjoint⟩
  unfold RCorr K_RecoveryCorr RecoveryCorr
  have ag : Module.ECGlob A RA := inferInstance
  have ha := ag.le.trans hm.restr
  exact ⟨by fp_finite,by fp_disjoint⟩

theorem ROW_noise : Module.Declared ROW (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  unfold ROW K_BUUOWMod
  have ag : Module.ECGlob A RA := inferInstance
  have ha := ag.le.trans hm.restr
  exact ⟨by fp_finite,by fp_disjoint⟩

end
end MLKEM.Security.Specification.FO_UU
