import MLKEM.Security.Specification.FO_TT.Recovery.ListBound
import MLKEM.Security.Specification.FO_TT.Conclusion

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

noncomputable abbrev tightVars : Finset VariableName :=
  listVars ∪ (by
    ec_region CO1.pk, CO1.sk, CO1.counter, CO1.i, CO1.queried, CO1.bad)

section
variable (A : PKEROM.PCVA_ADV) [Module.Declared A listVars]
variable (Z : Module.Varset) [Module.Declared Z listVars]

variable [Countable ciphertext]
variable [Countable randomness] [Countable pkey] [Countable skey]

attribute [local ec_random] kg_ll randd_ll

-- Resolve the nested module restrictions in the OWvsIND application.
set_option maxHeartbeats 550000 in
set_option synthInstance.maxSize 2048 in
theorem pre_conclusion_cpa (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma)
    (A_count : PCVACount(A, Z))
    (A_ll : PCVALossless(A, Z)) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    2 * |Pr[ Base.CPA(BasePKE,Base.OWvsIND.Bowl(Base.OWvsIND.BL(AdvOW(A)))).main () @ &mem : §res ] - 1/2| +
    2 * |Pr[ Base.CPA(BasePKE,Base.OWvsIND.Bowl(AdvOWL_query(A))).main () @ &mem : §res ] - 1/2| +
    Pr[ Base.Correctness_Adv(BasePKE,Base.BOWp(BasePKE,AdvOW(A))).main () @ &mem : §res ] +
    Pr[ PKEROM.Correctness_Adv(RO.RO.asRO,TT,AdvCorr).main () @ &mem : §res ] +
    (qV : ℝ) * gamma + 2 * ((qH + qP + 1 : ℤ) : ℝ) * Base.eps_msg := by
  -- EC: move: ... (G3_OW_CPA &m) (G3_CPA_query &m A_count A_ll).
  have h := OW_PCVA_before_guess mem gamma gs A_count A_ll
  have q := G3_CPA_query mem A_count A_ll
  -- EC: have ow2ind := OWvsIND.ow_ind BasePKE (AdvOW(A)) &m _ _ _ _; 1..3: by islossless.
  have ow2ind := Base.OWvsIND.ow_ind(BasePKE, AdvOW(A))
    mem (by islossless) (by islossless) (by islossless) ?find
  case find =>
    -- EC: apply (A_ll (CountH(RO.RO)) (CountO(O_AdvOW))).
    islossless
    apply A_ll(AdvH, AdvV)
    all_goals islossless
  rw [Int.cast_add, Int.cast_one]
  linarith only [h, q, ow2ind]

end

section
variable (A : PKEROM.PCVA_ADV) [Module.Declared A tightVars]
variable (Z : Module.Varset) [Module.Declared Z tightVars]

variable [Countable ciphertext]
variable [Countable randomness] [Countable pkey] [Countable skey]

set_option maxHeartbeats 600000 in
set_option synthInstance.maxSize 2048 in
set_option synthInstance.maxHeartbeats 120000 in
/-- FO_TT.ec 2162–2201. Tight reduction to two CPA games, two
correctness games, the spread term and uniform-message guessing. -/
theorem conclusion_cpa (mem : VariableAssignment) (gamma : ℝ)
    (counts : qH + qP + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (gs : gamma_spread_ok gamma)
    (A_count : PCVACount(A, Z))
    (A_ll : PCVALossless(A, Z)) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    2 * |Pr[ Base.CPA(BasePKE,Base.OWvsIND.Bowl(Base.OWvsIND.BL(AdvOW(A)))).main () @ &mem : §res ] - 1/2| +
    2 * |Pr[ Base.CPA(BasePKE,Base.OWvsIND.Bowl(AdvOWL_query(A))).main () @ &mem : §res ] - 1/2| +
    Pr[ Base.Correctness_Adv(BasePKE,Base.BOWp(BasePKE,AdvOW(A))).main () @ &mem : §res ] +
    ((qH + qP + 2 : ℤ) : ℝ) *
      Pr[ Base.Correctness_Adv(BasePKE,B(AdvCorr,RO.RO.asRO)).main () @ &mem : §res ] +
    (qV : ℝ) * gamma + 2 * ((qH + qP + 1 : ℤ) : ℝ) * Base.eps_msg := by
  -- EC: move: (pre_conclusion_cpa &m gamma_spread gs_ok A_count A_ll).
  -- EC: move: (correctness (AdvCorr(A)) &m qhc_small _ _).
  refine (pre_conclusion_cpa mem gamma gs A_count A_ll).trans ?_
  exact add_le_add_left (add_le_add_left
    (add_le_add_right
      (AdvCorr_correctness mem counts small A_count A_ll) _) _) _

end
end MLKEM.Security.Specification.FO_TT
