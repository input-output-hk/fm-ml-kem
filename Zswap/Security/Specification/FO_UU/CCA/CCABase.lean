import Zswap.Security.Specification.FO_UU.CCA.CCACorrectness
import Zswap.Security.Specification.FO_UU.CCA.CCAOracleCopy
import Zswap.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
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

variable [hT : Footprint.Restricted RA (T.CO1.pk.footprint ⊔ T.CO1.sk.footprint ⊔
    T.CO1.i.footprint ⊔ T.CO1.bad.footprint ⊔ T.CO1.queried.footprint ⊔ T.CO1.counter.footprint ⊔
    T.CountO.c_h.footprint ⊔ T.CountO.c_cvo.footprint ⊔ T.CountO.c_pco.footprint ⊔
    T.RO.RO.m.footprint ⊔ T.RO.FRO.m.footprint)]

variable [Countable ciphertext]

variable [Countable randomness]

-- Resolve the adversary restrictions shared by the three games.
theorem cca_to_base_correctness (mem : VariableAssignment)
    (bounds : qHC = qHT + qHU + 2)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ])
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :

    |Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] - 1/2| ≤
      |Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,D).main () @ &mem : §res ]| +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUC,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUCI,T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.PKEROM.OW_PCVA(T.RO.LRO,T.TT,BUUOWMod).main () @ &mem : §res ] := by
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
  -- EC: have concuu:= conclusion_cca_pre A &m A_ll.
  have pre := @conclusion_cca_pre _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params A
    ⟨by fp_finite,by fp_disjoint⟩ RA _
      ⟨(inferInstance : Footprint.Restricted RA RO1.RO.m.footprint).finite,by fp_disjoint⟩ _ _ mem A_ll
  -- EC: have corruu1 := Top.TT.correctness (BUUC(A)) &m qhcb _ _.
  have c := @correctness_buuc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params A
    ⟨by fp_finite,by fp_disjoint⟩ RA _
      ⟨(inferInstance : Footprint.Restricted RA RO1.RO.m.footprint).finite,by fp_disjoint⟩ _ _ mem bounds.ge small A_count A_ll
  have i := @correctness_buuci _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params A
    ⟨by fp_finite,by fp_disjoint⟩ RA _
      ⟨(inferInstance : Footprint.Restricted RA RO1.RO.m.footprint).finite,by fp_disjoint⟩ _ _ mem (by omega) small A_count A_ll
  letI : Module.Declared BUUC (RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔
      FunRO.f.footprint ⊔ T.RO.RO.m.footprint) :=
    ⟨by fp_finite,fvP_BUUC.trans (by fp_disjoint)⟩
  letI : Module.Declared BUUCI (RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔
      FunRO.f.footprint ⊔ T.RO.RO.m.footprint) :=
    ⟨by fp_finite,fvP_BUUCI.trans (by fp_disjoint)⟩
  letI : Module.Declared BUUOWMod (RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔
      FunRO.f.footprint ⊔ T.RO.RO.m.footprint) :=
    ⟨by fp_finite,fvP_BUUOWMod.trans (by fp_disjoint)⟩
  -- EC: by byequiv => //;proc;inline *;sim.
  rw [corr_copy BUUC mem, corr_copy BUUCI mem, ow_copy BUUOWMod mem] at pre
  rw [show ((qHT + qHU + 3 : ℤ) : ℝ) = (qHC : ℝ) + 1 by rw [bounds]; push_cast; ring]
  exact pre.trans (add_le_add_left (add_le_add (add_le_add_right c _) i) _)

end
end Zswap.Security.Specification.FO_UU
