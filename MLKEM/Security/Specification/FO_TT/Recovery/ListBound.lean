import MLKEM.Security.Specification.FO_TT.Recovery.ListRecovery
import MLKEM.Security.Specification.FO_TT.Recovery.ListState

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

section
variable (A : PKEROM.PCVA_ADV) [Module.Declared A listVars]
variable (Z : Module.Varset) [Module.Declared Z listVars]

variable [Countable ciphertext]

attribute [local ec_random] kg_ll randd_ll

-- Resolve the nested module restrictions in the OWvsIND application.
set_option synthInstance.maxSize 2048 in
/-- FO_TT.ec 2064–2125. Reduce the logged challenge to CPA with the
entire list, paying for the list length only in the guessing term. -/
theorem G3_CPA_query (mem : VariableAssignment)
    (A_count : PCVACount(A, Z))
    (A_ll : PCVALossless(A, Z)) :
    Pr[ G3(A).main () @ &mem :
      dec (§PKEROM.OW_PCVA.sk).2 §PKEROM.OW_PCVA.cc = some §Gm.m ∧
      FMap.dom §RO.RO.m §Gm.m ] ≤
    2 * (((qH + qP : ℤ) : ℝ) * Base.eps_msg +
      |Pr[ Base.CPA(BasePKE,Base.OWvsIND.Bowl(AdvOWL_query(A))).main () @ &mem : §res ] - 1/2|) := by
  -- EC: case (qH = 0 /\ qP = 0).
  rcases (add_nonneg ge0_qH ge0_qP).eq_or_lt with hz | hn
  · rw [G3_query_zero mem hz.symm A_count, ← hz, Int.cast_zero, zero_mul, zero_add]
    positivity
  -- EC: have := OWvsIND.ow_ind_l BasePKE (AdvOWL_query(A)) &m (qH + qP) _ _ _ _ _ _;2..4:by islossless.
  refine (G3_list mem hn).trans ?_
  exact Base.OWvsIND.ow_ind_l(BasePKE, AdvOWL_query(A))
    mem (qH + qP) hn.le (by islossless) (by islossless) (by islossless)
    (AdvOWL_ll hn A_ll) (AdvOWL_size A_count)

end
end MLKEM.Security.Specification.FO_TT
