import MLKEM.Security.Specification.FO_TT.Match.Spread

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

section
variable (B : Hybrid0.AdvOrclb) [Module.Declared B matchVars]

variable [Countable pkey] [Countable skey] [Countable ciphertext]
set_option maxHeartbeats 600000 in
theorem hyb_gamma [_hB : Module.Declared B (by ec_region Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0)]
    (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma) :
    Pr[ H_bad_(Hybrid0.HybGame(B,Orclb,Selected)).main () @ &mem :
      §Orclb1.bad ∧ §H_bad_.c ≤ 1 ] ≤ gamma := by
  have H := HA_gamma(HA0) mem gamma gs
  simpa only [HA0.apply_simp, HA0.main.apply_simp, Hybrid0.HybGame.apply_simp,
    Hybrid.Adv.main.mk_simp] using H
end

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0}

variable [Countable ciphertext] [Countable pkey] [Countable skey]
attribute [local ec_random] kg_ll dplaintext_ll randd_ll dout_ll

variable [hA : Module.Declared A matchVars]

set_option maxHeartbeats 600000 in
theorem H_bad_gamma_spread (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma) :
    Pr[ H_bad_(Hybrid0.HybGame(G0,Orclb,Selected)).main () @ &mem :
      §Orclb1.bad ∧ §H_bad_.c ≤ 1 ] ≤ gamma := by
  exact hyb_gamma(G0) mem gamma gs

end
end MLKEM.Security.Specification.FO_TT
