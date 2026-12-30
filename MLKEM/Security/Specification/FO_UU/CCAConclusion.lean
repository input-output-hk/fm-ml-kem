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

-- The two source restrictions together cover the correctness games.
local instance {M : Type 1} [IsModule M] {B : M}
    [Module.Declared B uuState] [Module.Declared B ttState] :
    Module.Declared B corrState := by fp_disjoint

section
variable (A : KEMROMx2.CCA_ADV) [Module.Declared A uuState]
variable (Z : Module.Varset) [Module.Declared Z uuState]

variable [hFull : Module.Declared A ttState] [hz : Module.Declared Z ttState]

variable [Countable ciphertext] [Countable randomness] [Countable pkey] [Countable skey]

include hFull hz

/-- FO_UU.ec 1451–1512. The first CCA bound retains the base recovery experiment
for an adversary that selects a query. -/
theorem conclusion (mem : VariableAssignment)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : CCAx2Count(A, Z))
    (A_ll : CCAx2Lossless(A, Z)) :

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
  have concuu := cca_to_base_correctness mem (by omega) small A_count A_ll
  have owcca := (recovery_buuowmod (hT := hFull) (hZ := hz) mem qh v0 p0 hc small A_count A_ll).1
  linarith only [concuu, owcca]

/-- FO_UU.ec 1516–1573. The two-oracle KEM CCA advantage is bounded by two
base CPA advantages, four correctness terms, the PRF gap and message guessing. -/
theorem conclusion_cpa (mem : VariableAssignment)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : CCAx2Count(A, Z))
    (A_ll : CCAx2Lossless(A, Z)) :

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
  have concuu := cca_to_base_correctness mem (by omega) small A_count A_ll
  have owcca := (recovery_buuowmod (hT := hFull) (hZ := hz) mem qh v0 p0 hc small A_count A_ll).2
  linarith only [concuu, owcca]

end
end MLKEM.Security.Specification.FO_UU
