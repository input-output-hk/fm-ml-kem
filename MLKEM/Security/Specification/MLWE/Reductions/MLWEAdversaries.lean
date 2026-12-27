import MLKEM.Security.Specification.MLWE.Correctness.MLWEKEMCorrectness

/-! MLWE_PKE_Hash.ec, conclusion. Record which variables each outer
reduction uses before applying it to the single-oracle adversary. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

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

variable [hu : RestrictedRegion RA uuState]
  [ht : RestrictedRegion RA ttState]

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
end MLKEM.Security.Specification.FO_UU
