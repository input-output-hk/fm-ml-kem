import MLKEM.Security.Specification.FO_TT.Match.Spread

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))


section
declare module B <: Hybrid0.AdvOrclb {-RO.RO.m, -Orclb1.bad, -RO.FRO.m, -H_bad_.c} with glob RB

variable [Countable pkey] [Countable skey] [Countable ciphertext]
theorem hyb_gamma (_hB : Footprint.Restricted RB (Hybrid0.HybOrcl.l.footprint ⊔ Hybrid0.HybOrcl.l0.footprint))
    (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma) :
    Pr[ H_bad_(Hybrid0.HybGame(B,Orclb,Selected)).main () @ &mem :
      §Orclb1.bad ∧ §H_bad_.c ≤ 1 ] ≤ gamma := by
  have H := HA_gamma(cloneName, params, HA0) mem gamma gs
  simpa only [HA0.apply_simp, HA0.main.apply_simp, Hybrid0.HybGame.apply_simp,
    Hybrid.Adv.main.mk_simp] using H
end

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0}

variable [Countable ciphertext] [Countable pkey] [Countable skey]
attribute [local ec_random] kg_ll dplaintext_ll randd_ll dout_ll

variable [hA : Footprint.Restricted (FVP.fvP A).glob (RO.RO.m.footprint ⊔ Orclb1.bad.footprint ⊔
    RO.FRO.m.footprint ⊔ H_bad_.c.footprint)]

theorem H_bad_gamma_spread (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma) :
    Pr[ H_bad_(Hybrid0.HybGame(G0,Orclb,Selected)).main () @ &mem :
      §Orclb1.bad ∧ §H_bad_.c ≤ 1 ] ≤ gamma := by
  letI := declareExtension G0_glob hA (by fp_disjoint)
  refine hyb_gamma(cloneName, params, G0, (_)) ?_ mem gamma gs
  have h := Footprint.Restricted.glob_declared A (S := Hybrid0.HybOrcl.l.footprint ⊔
      Hybrid0.HybOrcl.l0.footprint)
  exact ⟨h.finite.sup (by fp_finite), sup_le h.restr (by fp_disjoint)⟩

end
end MLKEM.Security.Specification.FO_TT
