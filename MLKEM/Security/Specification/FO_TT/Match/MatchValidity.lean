import MLKEM.Security.Specification.FO_TT.Match.MatchHybrid

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

section
variable (A : PKEROM.PCVA_ADV) [Module.Declared A validityVars]
variable (Z : Module.Varset) [Module.Declared Z validityVars]

variable [Countable ciphertext] [Countable pkey] [Countable skey]
attribute [local ec_random] kg_ll dplaintext_ll randd_ll dout_ll

variable [Countable randomness]
  [hA : Module.Declared A matchVars] [hZ : Module.Declared Z matchVars]

set_option maxHeartbeats 600000 in
/-- FO_TT.ec 1388–1408. Multiplication by a nonnegative qV works
also for zero. The guard variables are private to the instrumented game. -/
theorem G0_G1_1 (mem : VariableAssignment)
    (A_count : PCVACount(A, Z))
    (A_ll : PCVALossless(A, Z)) :
    Pr[ Hybrid0.Ln(Orclb,G0).main () @ &mem : §res ] ≤
    Pr[ Hybrid0.Rn(Orclb,G0).main () @ &mem : §res ] +
      (qV : ℝ) * Pr[ H_bad_(Hybrid0.HybGame(G0,Orclb,Hybrid0.R(Orclb1))).main () @ &mem :
        §Orclb1.bad ] := by
  -- EC: have -> := G0_G1 &m A_count A_ll.
  rw [G0_G1 mem A_count A_ll]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast ge0_qV)
  apply sub_le_iff_le_add'.mpr
  refine hyb_bad(G0, (Module.varset (by ec_region A, Z))) mem ?_
  · -- EC: apply (A_ll (<:CountH(G0(Ob, HybOrcl(Ob, O)).H)) ...); islossless.
    intro Ob0 _ O _ oll leak ll rr
    islossless
    all_goals try assumption
    apply A_ll((_), (_))
    all_goals islossless
    all_goals assumption

theorem OW_PCVA_bad (mem : VariableAssignment)
    (A_count : PCVACount(A, Z))
    (A_ll : PCVALossless(A, Z)) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ Hybrid0.Rn(Orclb,G0).main () @ &mem : §res ] +
      (qV : ℝ) * Pr[ H_bad_(Hybrid0.HybGame(G0,Orclb,Hybrid0.R(Orclb1))).main () @ &mem :
        §Orclb1.bad ] := by
  apply le_trans (OW_PCVA_G_PCO2 mem)
  rw [G_PCO2_G0 mem]
  exact G0_G1_1 mem A_count A_ll

end
end MLKEM.Security.Specification.FO_TT
