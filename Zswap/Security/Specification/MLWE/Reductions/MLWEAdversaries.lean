import Zswap.Security.Specification.MLWE.Correctness.MLWEKEMCorrectness

/-! MLWE_PKE_Hash.ec, conclusion. Record which variables each outer
reduction uses before applying it to the single-oracle adversary. -/

set_option ec.strict true
namespace Zswap.Security.Specification.PKE
open GaudisCrypt GaudisCrypt.EC
open scoped Classical
variable {pkey plaintext ciphertext : Type}
  [Inhabited pkey] [Inhabited plaintext] [Inhabited ciphertext]
  [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext))

@[fp_bound] theorem fvP_Bowl_outer : FVP.fvP OWvsIND.Bowl ≤
    (OWvsIND.Bowl.pk.footprint ⊔ (OWvsIND.Bowl.l.footprint ⊔ (OWvsIND.Bowl.m0.footprint ⊔ OWvsIND.Bowl.m1.footprint))) := by
  fp_module (Lens.pair OWvsIND.Bowl.pk (Lens.pair OWvsIND.Bowl.l (Lens.pair OWvsIND.Bowl.m0 OWvsIND.Bowl.m1)))

end Zswap.Security.Specification.PKE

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

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

-- Check the nested oracle applications and the reduction's global writes.
@[fp_bound] theorem fvP_B_outer : FVP.fvP T.B ≤
    (T.CO1.i.footprint ⊔ (T.CO1.counter.footprint ⊔ (T.CO1.pk.footprint ⊔ (T.CO1.sk.footprint ⊔ (T.CO1.queried.footprint ⊔ T.CO1.bad.footprint))))) := by
  fp_module (Lens.pair T.CO1.i (Lens.pair T.CO1.counter (Lens.pair T.CO1.pk (Lens.pair T.CO1.sk (Lens.pair T.CO1.queried T.CO1.bad)))))

-- Check the nested oracle applications and the reduction's global writes.
@[fp_bound] theorem fvP_BOWp_outer : FVP.fvP T.Base.BOWp ≤
    T.Base.OW_CPA.m.footprint := by
  fp_module T.Base.OW_CPA.m

@[fp_bound] theorem fvP_BL_outer : FVP.fvP T.Base.OWvsIND.BL ≤ ⊥ := by fp_module

section
declare module D <: T.PKEROM.CORR_ADV

theorem corr_find_ll (h : islossless D(T.CO1(T.RO.RO.asRO)).find) :
    islossless T.B(D,T.RO.RO.asRO).find := by
  have hi := dinter_ll 0 qHC ge0_qHC
  islossless
  all_goals first | exact hi | exact T.CO1_lossless | exact h

end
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

-- EC: reduction modules of Security768.ec and Security1024.ec.
noncomputable abbrev ROW : T.Base.CORR_ADV :=
  T.Base.BOWp(T.BasePKE,T.AdvOW(K_BUUOWMod))
noncomputable abbrev RCorr : T.Base.CORR_ADV :=
  T.B(K_RecoveryCorr,T.RO.RO.asRO)
noncomputable abbrev RCI : T.Base.CORR_ADV := T.B(K_BUUCI,T.RO.RO.asRO)
noncomputable abbrev RC : T.Base.CORR_ADV := T.B(K_BUUC,T.RO.RO.asRO)
noncomputable abbrev RIND : T.Base.Adversary :=
  T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(K_BUUOWMod)))
noncomputable abbrev ROWLq : T.Base.Adversary :=
  T.Base.OWvsIND.Bowl(T.AdvOWL_query(K_BUUOWMod))

theorem row_ll : islossless ROW.find := by islossless
theorem rind_choose_ll : islossless RIND.choose := by islossless
theorem rowl_choose_ll : islossless ROWLq.choose := by islossless

end
end Zswap.Security.Specification.FO_UU
