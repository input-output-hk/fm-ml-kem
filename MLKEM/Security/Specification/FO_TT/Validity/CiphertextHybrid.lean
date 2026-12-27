import MLKEM.Security.Specification.FO_TT.Validity.CiphertextCount
import MLKEM.Security.Specification.FO_TT.Validity.CiphertextValidity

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

set_option maxHeartbeats 600000 in
/-- FO_TT.ec 1265–1306. Gaudi needs a bound on the state of the
constructed adversary and countable game types for the hybrid theorem. -/
theorem G0_G1 (mem : VariableAssignment)
    (A_count : PCVACount(A, RA))
    (A_ll : PCVALossless(A, RA)) :
    Pr[ Hybrid0.Ln(Orclb,G0).main () @ &mem : §res ] =
    Pr[ Hybrid0.Rn(Orclb,G0).main () @ &mem : §res ] +
      (qV : ℝ) * (Pr[ Hybrid0.HybGame(G0,Orclb,Hybrid0.L(Orclb)).main () @ &mem : §res ] -
        Pr[ Hybrid0.HybGame(G0,Orclb,Hybrid0.R(Orclb)).main () @ &mem : §res ]) := by
  apply sub_eq_iff_eq_add'.mp
  -- EC: have /= /# := Hybrid_restr Orclb G0 _ _ _ _ _ &m (fun _ _ _ r => r).
  refine Hybrid0.Hybrid_restr(Orclb, G0, (RA ∪ globalsOfModule G0)) mem (fun _ _ r => r) ?_ ?_ ?_ ?_ ?_
  · -- EC: by islossless.
    islossless
  · islossless
  · islossless
  · -- EC: move=> Ob0 LR orcl_ll leaks_ll orclL_ll orclR_ll.
    intro Ob0 _ O _ oll leak ll rr
    islossless
    all_goals try assumption
    apply A_ll((_), (_))
    all_goals islossless
    all_goals assumption
  · exact G0_calls A_count

variable [Countable randomness]

theorem OW_PCVA_G1 (mem : VariableAssignment)
    (A_count : PCVACount(A, RA))
    (A_ll : PCVALossless(A, RA)) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ Hybrid0.Rn(Orclb,G0).main () @ &mem : §res ] +
      (qV : ℝ) * (Pr[ Hybrid0.HybGame(G0,Orclb,Hybrid0.L(Orclb)).main () @ &mem : §res ] -
        Pr[ Hybrid0.HybGame(G0,Orclb,Hybrid0.R(Orclb)).main () @ &mem : §res ]) := by
  rw [← G0_G1 mem A_count A_ll, ← G_PCO2_G0 mem]
  exact OW_PCVA_G_PCO2 mem

end
end MLKEM.Security.Specification.FO_TT
