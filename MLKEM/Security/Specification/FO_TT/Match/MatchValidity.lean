import MLKEM.Security.Specification.FO_TT.Match.MatchHybrid

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0} with glob RA

variable [Countable ciphertext] [Countable pkey] [Countable skey]
attribute [local ec_random] kg_ll dplaintext_ll randd_ll dout_ll

variable [Countable randomness]
  [hA : RestrictedRegion RA (by ec_region RO.RO.m, Orclb1.bad, RO.FRO.m, H_bad_.c)]

set_option maxHeartbeats 600000 in
/-- FO_TT.ec 1388–1408. Multiplication by a nonnegative qV works
also for zero. The guard variables are private to the instrumented game. -/
theorem G0_G1_1 (mem : VariableAssignment)
    (A_count : PCVACount(A, RA))
    (A_ll : PCVALossless(A, RA)) :
    Pr[ Hybrid0.Ln(Orclb,G0).main () @ &mem : §res ] ≤
    Pr[ Hybrid0.Rn(Orclb,G0).main () @ &mem : §res ] +
      (qV : ℝ) * Pr[ H_bad_(Hybrid0.HybGame(G0,Orclb,Hybrid0.R(Orclb1))).main () @ &mem :
        §Orclb1.bad ] := by
  -- EC: have -> := G0_G1 &m A_count A_ll.
  rw [G0_G1 mem A_count A_ll]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by exact_mod_cast ge0_qV)
  apply sub_le_iff_le_add'.mpr
  refine hyb_bad(G0, (RA ∪ globalsOfModule G0)) mem ?_
  · -- EC: apply (A_ll (<:CountH(G0(Ob, HybOrcl(Ob, O)).H)) ...); islossless.
    intro Ob0 _ O _ oll leak ll rr
    islossless
    all_goals try assumption
    apply A_ll((_), (_))
    all_goals islossless
    all_goals assumption

theorem OW_PCVA_bad (mem : VariableAssignment)
    (A_count : PCVACount(A, RA))
    (A_ll : PCVALossless(A, RA)) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ Hybrid0.Rn(Orclb,G0).main () @ &mem : §res ] +
      (qV : ℝ) * Pr[ H_bad_(Hybrid0.HybGame(G0,Orclb,Hybrid0.R(Orclb1))).main () @ &mem :
        §Orclb1.bad ] := by
  apply le_trans (OW_PCVA_G_PCO2 mem)
  rw [G_PCO2_G0 mem]
  exact G0_G1_1 mem A_count A_ll

end
end MLKEM.Security.Specification.FO_TT
