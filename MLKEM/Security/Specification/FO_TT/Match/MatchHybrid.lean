import MLKEM.Security.Specification.FO_TT.Match.MatchBound

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

section
variable (B : Hybrid0.AdvOrclb) [Module.Declared B matchVars]

-- EC partially applies HybGame to B. Gaudi has a single tuple argument.
module HA0 using (Ob : Hybrid0.Orclb, O : Hybrid0.Orcl) : Hybrid0.Adv {
  proc main = Hybrid0.HybGame(B,Ob,O).main;
}

@[local ec_random] theorem hyb_index_ll :
    is_lossless (dinter 0 (max 0 (Hybrid0.q - 1))) :=
  dinter_ll _ _ (le_max_left _ _)

variable (Z : Module.Varset) [Module.Declared Z matchVars]
variable [Countable randomness] [Countable pkey] [Countable skey] [Countable ciphertext]
set_option maxHeartbeats 600000 in
theorem hyb_bad
    [hB : Module.Declared B (by ec_region Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0)]
    [hZ : Module.Declared Z (by ec_region Hybrid0.HybOrcl.l, Hybrid0.HybOrcl.l0)]
    (mem : VariableAssignment)
    (B_ll : ∀ (Ob <: Hybrid0.Orclb {-B,-Z}), ∀ (O <: Hybrid0.Orcl {-B,-Z}),
      islossless O.orcl → islossless Ob.leaks → islossless Ob.orclL → islossless Ob.orclR →
      islossless B(Ob,O).main) :
    Pr[ Hybrid0.HybGame(B,Orclb,Hybrid0.L(Orclb)).main () @ &mem : §res ] ≤
    Pr[ Hybrid0.HybGame(B,Orclb,Hybrid0.R(Orclb)).main () @ &mem : §res ] +
    Pr[ H_bad_(Hybrid0.HybGame(B,Orclb,Hybrid0.R(Orclb1))).main () @ &mem : §Orclb1.bad ] := by
  -- EC: have /# := HA_bad1 (HybGame(G0)) &m _.
  have H := HA_bad1(HA0, (Module.varset (by ec_region B, Z))) mem
  simp only [HA0.apply_simp, HA0.main.apply_simp, Hybrid0.HybGame.apply_simp,
    Hybrid.Adv.main.mk_simp] at H ⊢
  apply H
  -- EC: move=> Ob O orcl_ll leaks_ll orclL_ll orclR_ll; islossless.
  intro Ob _ O _ oll leak ll rr
  islossless
  apply B_ll((_), (_))
  all_goals first | assumption | (islossless <;> assumption)

end
end MLKEM.Security.Specification.FO_TT
