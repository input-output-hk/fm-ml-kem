import MLKEM.Security.Specification.Gaudi.ExtendGlob
import MLKEM.Security.Specification.FO_UU.CCA.CCALossless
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
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf, -T.CO1.pk, -T.CO1.sk, -T.CO1.i, -T.CO1.bad, -T.CO1.queried, -T.CO1.counter,
  -T.CountO.c_h, -T.CountO.c_cvo, -T.CountO.c_pco, -T.RO.RO.m, -T.RO.FRO.m} with glob RA

variable [Countable ciphertext]

variable [Countable randomness]

-- EC: have corruu1 := Top.TT.correctness (BUUC(A)) &m qhcb _ _.
-- Elaborate the combined adversary and oracle footprint in the TT application.
theorem correctness_buuc (mem : VariableAssignment)
    (qbounds : qHT + qHU + 2 ≤ qHC)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ])
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    Pr[ T.PKEROM.Correctness_Adv(T.RO.RO.asRO,T.TT,BUUC).main () @ &mem : §res ] ≤
    ((qHC : ℝ) + 1) * Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUC,T.RO.RO.asRO)).main () @ &mem : §res ] := by
  letI : Module.ECGlob BUUC (RA ⊔ (KEMROMx2.CCA.sk.footprint ⊔
        (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔
        (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ (RO2.RO.m.footprint ⊔ (J.RF.m.footprint ⊔
        (CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint))))))))))) :=
    extendGlob A BUUC (by fp_finite) fvP_BUUC
  letI hr : Footprint.Restricted (RA ⊔ (KEMROMx2.CCA.sk.footprint ⊔
        (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔
        (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ (RO2.RO.m.footprint ⊔ (J.RF.m.footprint ⊔
        (CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint))))))))))) (T.RO.RO.m.footprint ⊔
        T.RO.FRO.m.footprint ⊔ T.CO1.pk.footprint ⊔ T.CO1.sk.footprint ⊔
    T.CO1.counter.footprint ⊔ T.CO1.i.footprint ⊔ T.CO1.queried.footprint ⊔ T.CO1.bad.footprint) :=
    by
      have h : Footprint.Restricted RA (T.RO.RO.m.footprint ⊔ T.RO.FRO.m.footprint ⊔
        T.CO1.pk.footprint ⊔ T.CO1.sk.footprint ⊔
    T.CO1.counter.footprint ⊔ T.CO1.i.footprint ⊔ T.CO1.queried.footprint ⊔ T.CO1.bad.footprint) := inferInstance
      exact ⟨h.finite.sup (by fp_finite), sup_le h.restr (by fp_disjoint)⟩
  letI : Module.Declared BUUC (T.RO.RO.m.footprint ⊔ T.RO.FRO.m.footprint ⊔ T.CO1.pk.footprint ⊔
        T.CO1.sk.footprint ⊔
    T.CO1.counter.footprint ⊔ T.CO1.i.footprint ⊔ T.CO1.queried.footprint ⊔ T.CO1.bad.footprint) :=
    ⟨by fp_finite, fvP_BUUC.trans (by fp_disjoint)⟩
  refine T.correctness BUUC (RA := (RA ⊔ (KEMROMx2.CCA.sk.footprint ⊔
        (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔
        (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ (RO2.RO.m.footprint ⊔ (J.RF.m.footprint ⊔
        (CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint)))))))))))) mem small ?_ ?_
  · intro O _
    exact @count_buuc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params A
      ⟨by fp_finite,by fp_disjoint⟩ RA _
      ⟨(inferInstance : Footprint.Restricted RA RO1.RO.m.footprint).finite,by fp_disjoint⟩ _ O ⟨by fp_finite,by fp_disjoint⟩ qbounds A_count
  · intro H _ h
    exact @BUUC_ll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params A
      ⟨by fp_finite,by fp_disjoint⟩ RA _
      ⟨(inferInstance : Footprint.Restricted RA RO1.RO.m.footprint).finite,by fp_disjoint⟩ _ H ⟨by fp_finite,by fp_disjoint⟩ h A_ll

-- EC: have corruu2 := Top.TT.correctness (BUUCI(A)) &m qhcb _ _.
-- Elaborate the combined adversary and oracle footprint in the TT application.
theorem correctness_buuci (mem : VariableAssignment)
    (qbounds : qHT + qHU + 1 ≤ qHC)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      ∀ (V <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountHx2.c_ht,-CountHx2.c_hu,-RA}),
      hoare[ A(CountHx2(H),V).guess : §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ])
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    Pr[ T.PKEROM.Correctness_Adv(T.RO.RO.asRO,T.TT,BUUCI).main () @ &mem : §res ] ≤
    ((qHC : ℝ) + 1) * Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUCI,T.RO.RO.asRO)).main () @ &mem : §res ] := by
  letI : Module.ECGlob BUUCI (RA ⊔ (KEMROMx2.CCA.sk.footprint ⊔
        (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔
        (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ (RO2.RO.m.footprint ⊔ (J.RF.m.footprint ⊔
        (CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint))))))))))) :=
    extendGlob A BUUCI (by fp_finite) fvP_BUUCI
  letI hr : Footprint.Restricted (RA ⊔ (KEMROMx2.CCA.sk.footprint ⊔
        (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔
        (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ (RO2.RO.m.footprint ⊔ (J.RF.m.footprint ⊔
        (CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint))))))))))) (T.RO.RO.m.footprint ⊔
        T.RO.FRO.m.footprint ⊔ T.CO1.pk.footprint ⊔ T.CO1.sk.footprint ⊔
    T.CO1.counter.footprint ⊔ T.CO1.i.footprint ⊔ T.CO1.queried.footprint ⊔ T.CO1.bad.footprint) :=
    by
      have h : Footprint.Restricted RA (T.RO.RO.m.footprint ⊔ T.RO.FRO.m.footprint ⊔
        T.CO1.pk.footprint ⊔ T.CO1.sk.footprint ⊔
    T.CO1.counter.footprint ⊔ T.CO1.i.footprint ⊔ T.CO1.queried.footprint ⊔ T.CO1.bad.footprint) := inferInstance
      exact ⟨h.finite.sup (by fp_finite), sup_le h.restr (by fp_disjoint)⟩
  letI : Module.Declared BUUCI (T.RO.RO.m.footprint ⊔ T.RO.FRO.m.footprint ⊔ T.CO1.pk.footprint ⊔
        T.CO1.sk.footprint ⊔
    T.CO1.counter.footprint ⊔ T.CO1.i.footprint ⊔ T.CO1.queried.footprint ⊔ T.CO1.bad.footprint) :=
    ⟨by fp_finite, fvP_BUUCI.trans (by fp_disjoint)⟩
  refine T.correctness BUUCI (RA := (RA ⊔ (KEMROMx2.CCA.sk.footprint ⊔
        (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔
        (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ (RO2.RO.m.footprint ⊔ (J.RF.m.footprint ⊔
        (CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint)))))))))))) mem small ?_ ?_
  · intro O _
    exact @count_buuci _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params A
      ⟨by fp_finite,by fp_disjoint⟩ RA _
      ⟨(inferInstance : Footprint.Restricted RA RO1.RO.m.footprint).finite,by fp_disjoint⟩ _ O ⟨by fp_finite,by fp_disjoint⟩ qbounds A_count
  · intro H _ h
    exact @BUUCI_ll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params A
      ⟨by fp_finite,by fp_disjoint⟩ RA _
      ⟨(inferInstance : Footprint.Restricted RA RO1.RO.m.footprint).finite,by fp_disjoint⟩ _ H ⟨by fp_finite,by fp_disjoint⟩ h A_ll

end
end MLKEM.Security.Specification.FO_UU
