import MLKEM.Security.Specification.FO_UU.CCA.CCALossless
import MLKEM.Security.Specification.Gaudi.ExtendGlob
import MLKEM.Security.Specification.FO_UU.CCA.CCARecovery
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf} with glob RA

-- Keep the oracle and transform exclusions separate for the nested reduction.
variable [hT : Footprint.Restricted RA (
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

variable [Countable ciphertext] [Countable randomness] [Countable pkey] [Countable skey]

/-- The correctness adversary in the recovery term of both FO_UU bounds. -/
noncomputable abbrev RecoveryCorr :=
  @T.AdvCorr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params BUUOWMod
    ⟨by fp_finite, fvP_BUUOWMod.trans (by
      have ag : Module.ECGlob A RA := inferInstance
      have h := ag.le.trans hT.restr
      fp_disjoint)⟩

-- Both the count and losslessness calls use the combined private region.
theorem recovery_buuowmod (mem : VariableAssignment)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ])
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :

    (Pr[ T.PKEROM.OW_PCVA(T.RO.LRO,T.TT,BUUOWMod).main () @ &mem : §res ] ≤
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(RecoveryCorr,T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(BUUOWMod))).main () @ &mem : §res ] +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(BUUOWMod)))).main () @ &mem : §res ] - 1/2| +
      ((qHT + qHU + 1 : ℤ) : ℝ) *
        Pr[ T.Base.OW_CPA(T.BasePKE,T.AdvOW_query(BUUOWMod)).main () @ &mem : §res ] +
      2 * T.Base.eps_msg) ∧
    (Pr[ T.PKEROM.OW_PCVA(T.RO.LRO,T.TT,BUUOWMod).main () @ &mem : §res ] ≤
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(BUUOWMod)))).main () @ &mem : §res ] - 1/2| +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.AdvOWL_query(BUUOWMod))).main () @ &mem : §res ] - 1/2| +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(BUUOWMod))).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(RecoveryCorr,T.RO.RO.asRO)).main () @ &mem : §res ] +
      2 * ((qHT + qHU + 2 : ℤ) : ℝ) * T.Base.eps_msg) := by
  have ha : Module.Declared A (
      KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔ RO1.RO.m.footprint ⊔
      RO1.FRO.m.footprint ⊔ RO2.RO.m.footprint ⊔ J.PRF.k.footprint ⊔ J.RF.m.footprint ⊔
      FunRO.f.footprint ⊔ UU2.lD.footprint ⊔ H1.bad.footprint ⊔ H2.merr.footprint ⊔
      H2.invert.footprint ⊔ H2.mtgt.footprint ⊔ CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint ⊔
      T.PKEROM.OW_PCVA.sk.footprint ⊔ T.PKEROM.OW_PCVA.cc.footprint ⊔ H2BOWMod.crd.footprint ⊔
      H2BOWMod.mf.footprint) := inferInstance
  have hr : Footprint.Restricted RA (
      KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔ RO1.RO.m.footprint ⊔
      RO1.FRO.m.footprint ⊔ RO2.RO.m.footprint ⊔ J.PRF.k.footprint ⊔ J.RF.m.footprint ⊔
      FunRO.f.footprint ⊔ UU2.lD.footprint ⊔ H1.bad.footprint ⊔ H2.merr.footprint ⊔
      H2.invert.footprint ⊔ H2.mtgt.footprint ⊔ CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint ⊔
      T.PKEROM.OW_PCVA.sk.footprint ⊔ T.PKEROM.OW_PCVA.cc.footprint ⊔ H2BOWMod.crd.footprint ⊔
      H2BOWMod.mf.footprint) := inferInstance
  have hJoined := (Footprint.le_compl_comm _ _).mpr (sup_le
    ((Footprint.le_compl_comm _ _).mp hr.restr) ((Footprint.le_compl_comm _ _).mp hT.restr))
  have ag : Module.ECGlob A RA := inferInstance
  have hj := (Footprint.le_compl_comm _ _).mpr (sup_le
    ((Footprint.le_compl_comm _ _).mp ha.restr) ((Footprint.le_compl_comm _ _).mp (ag.le.trans hT.restr)))
  letI g : Module.ECGlob BUUOWMod (RA ⊔ (KEMROMx2.CCA.sk.footprint ⊔
        (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔
        (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ (RO2.RO.m.footprint ⊔ (J.RF.m.footprint ⊔
        (CountHx2.c_ht.footprint ⊔ (CountHx2.c_hu.footprint ⊔ (H2BOWMod.crd.footprint ⊔
        H2BOWMod.mf.footprint))))))))))))) :=
    extendGlob A BUUOWMod (by fp_finite) fvP_BUUOWMod
  have h := hT
  letI r : Footprint.Restricted (RA ⊔ (KEMROMx2.CCA.sk.footprint ⊔
        (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔
        (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ (RO2.RO.m.footprint ⊔ (J.RF.m.footprint ⊔
        (CountHx2.c_ht.footprint ⊔ (CountHx2.c_hu.footprint ⊔ (H2BOWMod.crd.footprint ⊔
        H2BOWMod.mf.footprint))))))))))))) (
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
      T.CO1.bad.footprint) :=
    ⟨h.finite.sup (by fp_finite), sup_le h.restr (by fp_disjoint)⟩
  refine @recovery_to_base _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params BUUOWMod
    ⟨g.finite, g.le.trans r.restr⟩ _ g r _ _ _ _ mem qh v0 p0 hc small ?_ ?_
  · -- EC: move => OA OB;apply(count_buuowmod A OA OB).
    intro H _ V _
    exact @count_buuowmod _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params A
      ⟨by fp_finite,by fp_disjoint⟩ RA _
      ⟨(inferInstance : Footprint.Restricted RA RO1.RO.m.footprint).finite,by fp_disjoint⟩ _ H ⟨by fp_finite,by fp_disjoint⟩
      V ⟨by fp_finite,by fp_disjoint⟩ p0 v0 qh.ge A_count
  · -- EC: by move => *;proc;inline *; call(:true);islossless.
    intro H _ V _ _ _ hl
    exact @BUUOWMod_ll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params A
      ⟨by fp_finite,by fp_disjoint⟩ RA _
      ⟨(inferInstance : Footprint.Restricted RA RO1.RO.m.footprint).finite,by fp_disjoint⟩ _ H ⟨by fp_finite,by fp_disjoint⟩
      V ⟨by fp_finite,by fp_disjoint⟩ hl A_ll

end
end MLKEM.Security.Specification.FO_UU
