import MLKEM.Security.Specification.FO_TT.Match.Spread

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

section
declare module B <: Hybrid0.AdvOrclb {-RO.RO.m, -Orclb1.bad, -RO.FRO.m, -H_bad_.c} with glob RB

variable [Countable pkey] [Countable skey] [Countable ciphertext]
set_option maxHeartbeats 600000 in
theorem hyb_gamma [_hB : RestrictedRegion RB (by ec_region Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0)]
    (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma) :
    Pr[ H_bad_(Hybrid0.HybGame(B,Orclb,Selected)).main () @ &mem :
      §Orclb1.bad ∧ §H_bad_.c ≤ 1 ] ≤ gamma := by
  have H := HA_gamma(HA0) mem gamma gs
  simpa only [HA0.apply_simp, HA0.main.apply_simp, Hybrid0.HybGame.apply_simp,
    Hybrid.Adv.main.mk_simp] using H
end

section
-- A declared module inherits the exclusions on its own globals.
attribute [local instance] RestrictedRegion.glob_declared
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0}

variable [Countable ciphertext] [Countable pkey] [Countable skey]
attribute [local ec_random] kg_ll dplaintext_ll randd_ll dout_ll

variable [hA : RestrictedRegion (globalsOfModule A) (by ec_region RO.RO.m, Orclb1.bad, RO.FRO.m, H_bad_.c)]

set_option maxHeartbeats 600000 in
theorem H_bad_gamma_spread (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma) :
    Pr[ H_bad_(Hybrid0.HybGame(G0,Orclb,Selected)).main () @ &mem :
      §Orclb1.bad ∧ §H_bad_.c ≤ 1 ] ≤ gamma := by
  exact hyb_gamma(G0, (globalsOfModule A ∪ globalsOfModule G0)) mem gamma gs

end
end MLKEM.Security.Specification.FO_TT
