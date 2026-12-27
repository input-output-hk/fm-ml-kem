import MLKEM.Security.Specification.FO_UU.CCA.CCARecovery

/-! FO_UU.ec 1443–1575. The shared steps in CCARecovery first apply
TT.correctness to BUUC and BUUCI, then bound recovery for BUUOWMod.
The first conclusion uses OWvsIND on the single-message adversary.
The second uses TT.conclusion_cpa on the list adversary. -/

set_option ec.strict true
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 2048
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local instance] ow_declared

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf} with glob RA

variable [hFull : RestrictedRegion RA ttState]

variable [Countable ciphertext] [Countable randomness] [Countable pkey] [Countable skey]

include params hFull in
private theorem correctness_restriction : RestrictedRegion RA
    restrictions {-T.CO1.pk, -T.CO1.sk, -T.CO1.i, -T.CO1.bad, -T.CO1.queried, -T.CO1.counter,
      -T.CountO.c_h, -T.CountO.c_cvo, -T.CountO.c_pco, -T.RO.RO.m, -T.RO.FRO.m} := by
  fp_disjoint

include hFull

/-- FO_UU.ec 1451–1512. The first CCA bound retains the base recovery experiment
for an adversary that selects a query. -/
theorem conclusion (mem : VariableAssignment)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : CCAx2Count(A, RA))
    (A_ll : CCAx2Lossless(A, RA)) :

    |Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] - 1/2| ≤
      |Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,D).main () @ &mem : §res ]| +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUC,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUCI,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(RecoveryCorr,T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(BUUOWMod))).main () @ &mem : §res ] +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(BUUOWMod)))).main () @ &mem : §res ] - 1/2| +
      ((qHT + qHU + 1 : ℤ) : ℝ) *
        Pr[ T.Base.OW_CPA(T.BasePKE,T.AdvOW_query(BUUOWMod)).main () @ &mem : §res ] +
      2 * T.Base.eps_msg := by
  haveI hT := correctness_restriction (cloneName := cloneName) (params := params) (RA := RA)
  have concuu := cca_to_base_correctness mem (by omega) small A_count A_ll
  have owcca := (recovery_buuowmod (hT := hFull) mem qh v0 p0 hc small A_count A_ll).1
  linarith only [concuu, owcca]

/-- FO_UU.ec 1516–1573. The two-oracle KEM CCA advantage is bounded by two
base CPA advantages, four correctness terms, the PRF gap and message guessing. -/
theorem conclusion_cpa (mem : VariableAssignment)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : CCAx2Count(A, RA))
    (A_ll : CCAx2Lossless(A, RA)) :

    |Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] - 1/2| ≤
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(BUUOWMod)))).main () @ &mem : §res ] - 1/2| +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.AdvOWL_query(BUUOWMod))).main () @ &mem : §res ] - 1/2| +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUC,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(BUUCI,T.RO.RO.asRO)).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B(RecoveryCorr,T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(BUUOWMod))).main () @ &mem : §res ] +
      |Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] - Pr[ J.IND(J.RF,D).main () @ &mem : §res ]| +
      2 * ((qHT + qHU + 2 : ℤ) : ℝ) * T.Base.eps_msg := by
  haveI hT := correctness_restriction (cloneName := cloneName) (params := params) (RA := RA)
  have concuu := cca_to_base_correctness mem (by omega) small A_count A_ll
  have owcca := (recovery_buuowmod (hT := hFull) mem qh v0 p0 hc small A_count A_ll).2
  linarith only [concuu, owcca]

end
end MLKEM.Security.Specification.FO_UU
