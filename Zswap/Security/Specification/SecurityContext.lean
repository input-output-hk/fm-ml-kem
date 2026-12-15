import Zswap.Security.Specification.Concrete

/-! Common adversary declaration for Security768.ec and Security1024.ec,
lines 20–34. Group just the module state restrictions from FO_UU.Applies.
The count, losslessness and probability premises stay in each theorem. -/

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) {pkhash : Type} [Inhabited pkhash]

noncomputable abbrev adapterState :=
  B1x2.hash.footprint ⊔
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
    RO2.RO.m.footprint

structure AdversaryState (A : KEMROM.CCA_ADV) (RA : Footprint VariableAssignment) : Prop where
  declared : Module.Declared A adapterState
  globals : Module.ECGlob A RA
  restricted : Footprint.Restricted RA adapterState
  uu : Footprint.Restricted RA (
    KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔ RO1.RO.m.footprint ⊔
    RO1.FRO.m.footprint ⊔ RO2.RO.m.footprint ⊔ J.PRF.k.footprint ⊔ J.RF.m.footprint ⊔
    FunRO.f.footprint ⊔ UU2.lD.footprint ⊔ H1.bad.footprint ⊔ H2.merr.footprint ⊔
    H2.invert.footprint ⊔ H2.mtgt.footprint ⊔ CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint ⊔
    T.PKEROM.OW_PCVA.sk.footprint ⊔ T.PKEROM.OW_PCVA.cc.footprint ⊔ H2BOWMod.crd.footprint ⊔
    H2BOWMod.mf.footprint)
  tt : Footprint.Restricted RA (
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
    T.CO1.bad.footprint)

end Zswap.Security.Specification.FO_UU

namespace Zswap.Security.Specification.Review
open GaudisCrypt GaudisCrypt.EC Models.Gaudi
open scoped Classical

variable [Models.Gaudi.Params]

abbrev AdversaryState (A : Games.Adversary) (RA : Footprint VariableAssignment) :=
  FO_UU.AdversaryState (plaintext := Seed) (randomness := Seed) (pkey := PublicKey)
    (skey := PKVec) (ciphertext := Ciphertext) (key := Seed) (K := Seed)
    (pkhash := Seed) "MLKEM.FO" A RA

abbrev DecOracle := KEM.CCA_ORC (ciphertext := Ciphertext) (key := Seed)
noncomputable abbrev CountH.c_h := FO_UU.CountH.c_h "MLKEM.FO"
noncomputable abbrev CountH := FO_UU.CountK (plaintext := Seed) (randomness := Seed)
  (key := Seed) (pkhash := Seed) "MLKEM.FO"
noncomputable abbrev J.IND := FO_UU.J.IND (ciphertext := Ciphertext) (key := Seed)

end Zswap.Security.Specification.Review
