import Zswap.Security.Specification.MLWE.Reductions.MLWEAdversaries

set_option ec.strict true
namespace Zswap.Security.Specification
open GaudisCrypt Security.Specification

structure Reductions (pkey skey plaintext ciphertext : Type)
    [Inhabited pkey] [Inhabited skey] [Inhabited plaintext] [Inhabited ciphertext] where
  rowq : PKE.CORR_ADV (pkey := pkey) (skey := skey) (plaintext := plaintext)
  row : PKE.CORR_ADV (pkey := pkey) (skey := skey) (plaintext := plaintext)
  rcorr : PKE.CORR_ADV (pkey := pkey) (skey := skey) (plaintext := plaintext)
  rci : PKE.CORR_ADV (pkey := pkey) (skey := skey) (plaintext := plaintext)
  rc : PKE.CORR_ADV (pkey := pkey) (skey := skey) (plaintext := plaintext)
  rind : PKE.Adversary (pkey := pkey) (plaintext := plaintext) (ciphertext := ciphertext)
  rowlq : PKE.Adversary (pkey := pkey) (plaintext := plaintext) (ciphertext := ciphertext)
  rejection : VariableAssignment → ℝ

end Zswap.Security.Specification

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

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

/-- Bind precisely the state restrictions required by these FO reductions.
The concrete games add their private state in P. -/
def Applies (qHK : ℤ)
    (P : KEMROM.CCA_ADV → Footprint VariableAssignment →
      Security.Specification.Reductions pkey skey plaintext ciphertext → Prop) : Prop :=
  ∀ (A : KEMROM.CCA_ADV) (RA : Footprint VariableAssignment)
    [Module.Declared A (B1x2.hash.footprint ⊔
      CountH.c_h.footprint ⊔
      RO.RO.m.footprint ⊔
      CountHx2.c_ht.footprint ⊔
      CountHx2.c_hu.footprint ⊔
      KEMROMx2.CCA.sk.footprint ⊔
      KEMROMx2.CCA.cstar.footprint ⊔
      KEMROM.CCA.sk.footprint ⊔
      KEMROM.CCA.cstar.footprint ⊔
      RO1.RO.m.footprint ⊔
      RO1.FRO.m.footprint ⊔
      RO2.FRO.m.footprint ⊔
      RO2.RO.m.footprint)]
    [Module.ECGlob A RA]
    [Footprint.Restricted RA (B1x2.hash.footprint ⊔
      CountH.c_h.footprint ⊔
      RO.RO.m.footprint ⊔
      CountHx2.c_ht.footprint ⊔
      CountHx2.c_hu.footprint ⊔
      KEMROMx2.CCA.sk.footprint ⊔
      KEMROMx2.CCA.cstar.footprint ⊔
      KEMROM.CCA.sk.footprint ⊔
      KEMROM.CCA.cstar.footprint ⊔
      RO1.RO.m.footprint ⊔
      RO1.FRO.m.footprint ⊔
      RO2.FRO.m.footprint ⊔
      RO2.RO.m.footprint)]
    [Footprint.Restricted RA (
    KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔ RO1.RO.m.footprint ⊔
    RO1.FRO.m.footprint ⊔ RO2.RO.m.footprint ⊔ J.PRF.k.footprint ⊔ J.RF.m.footprint ⊔
    FunRO.f.footprint ⊔ UU2.lD.footprint ⊔ H1.bad.footprint ⊔ H2.merr.footprint ⊔
    H2.invert.footprint ⊔ H2.mtgt.footprint ⊔ CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint ⊔
    T.PKEROM.OW_PCVA.sk.footprint ⊔ T.PKEROM.OW_PCVA.cc.footprint ⊔ H2BOWMod.crd.footprint ⊔
    H2BOWMod.mf.footprint)]
  [Footprint.Restricted RA (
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
    T.CO1.bad.footprint)],
  (∀ (H0 <: KHash {-CountH.c_h,-RA}),
      ∀ (D <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountH.c_h,-RA}),
      hoare[ A(CountK(H0),D).guess : §CountH.c_h = 0 ==> §CountH.c_h ≤ qHK ]) →
  (∀ (H0 <: KHash {-RA}), ∀ (D <: KDec {-RA}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) →
  P A RA {
    rowq := T.Base.BOWp(T.BasePKE,T.AdvOW_query(K_BUUOWMod))
    row := ROW
    rcorr := RCorr
    rci := RCI
    rc := RC
    rind := RIND
    rowlq := ROWLq
    rejection := fun mem =>
      |Pr[ J.IND(J.PRF,K_D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,K_D).main () @ &mem : §res ]|
  }

end Zswap.Security.Specification.FO_UU
