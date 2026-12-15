import Zswap.Security.Specification.FO_TT.Match.MatchBound

set_option ec.strict true
namespace Zswap.Security.Specification.FO_TT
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

-- EC partially applies HybGame to B. Gaudi has a single tuple argument.
module HA0 using (Ob : Hybrid0.Orclb, O : Hybrid0.Orcl) : Hybrid0.Adv {
  proc main = Hybrid0.HybGame(B,Ob,O).main;
}

@[fp_bound] theorem fvP_HA0 : FVP.fvP HA0 ≤ FVP.fvP B ⊔
    (Hybrid0.HybOrcl.l.footprint ⊔ Hybrid0.HybOrcl.l0.footprint) := by
  fp_module (Lens.pair Hybrid0.HybOrcl.l Hybrid0.HybOrcl.l0)

instance HA0_glob : Module.ECGlob HA0 (RB ⊔
    (Hybrid0.HybOrcl.l.footprint ⊔ Hybrid0.HybOrcl.l0.footprint)) := by
  refine ⟨by fp_finite, fvP_HA0.trans (sup_le_sup_right (Module.ECGlob.le (A := B)) _), ?_⟩
  obtain ⟨S,hS,h⟩ := (inferInstance : Module.ECGlob B RB).base
  exact ⟨S ⊔ (Hybrid0.HybOrcl.l.footprint ⊔ Hybrid0.HybOrcl.l0.footprint), by fp_finite,
    sup_le (h.trans (Footprint.glob_mono le_sup_left)) (Footprint.le_glob_of_le le_sup_right)⟩

@[local ec_random] theorem hyb_index_ll :
    is_lossless (dinter 0 (max 0 (Hybrid0.q - 1))) :=
  dinter_ll _ _ (le_max_left _ _)

variable [Countable randomness] [Countable pkey] [Countable skey] [Countable ciphertext]
theorem hyb_bad (mem : VariableAssignment)
    (B_ll : ∀ (Ob <: Hybrid0.Orclb {-RB}), ∀ (O <: Hybrid0.Orcl {-RB}),
      islossless O.orcl → islossless Ob.leaks → islossless Ob.orclL → islossless Ob.orclR →
      islossless B(Ob,O).main)
    (hB : Footprint.Restricted RB (Hybrid0.HybOrcl.l.footprint ⊔ Hybrid0.HybOrcl.l0.footprint)) :
    Pr[ Hybrid0.HybGame(B,Orclb,Hybrid0.L(Orclb)).main () @ &mem : §res ] ≤
    Pr[ Hybrid0.HybGame(B,Orclb,Hybrid0.R(Orclb)).main () @ &mem : §res ] +
    Pr[ H_bad_(Hybrid0.HybGame(B,Orclb,Hybrid0.R(Orclb1))).main () @ &mem : §Orclb1.bad ] := by
  letI : Footprint.Restricted (RB ⊔ (Hybrid0.HybOrcl.l.footprint ⊔ Hybrid0.HybOrcl.l0.footprint))
      (RO.RO.m.footprint ⊔ Orclb1.bad.footprint ⊔ RO.FRO.m.footprint ⊔ H_bad_.c.footprint) :=
    ⟨hB.finite.sup (by fp_finite), sup_le (by exact Footprint.Restricted.restr) (by fp_disjoint)⟩
  letI : Module.Declared HA0 (RO.RO.m.footprint ⊔ Orclb1.bad.footprint ⊔ RO.FRO.m.footprint ⊔
      H_bad_.c.footprint) := ⟨HA0_glob.finite, HA0_glob.le.trans Footprint.Restricted.restr⟩
  -- EC: have /# := HA_bad1 (HybGame(G0)) &m _.
  have H := HA_bad1 HA0 mem
  simp only [HA0.apply_simp, HA0.main.apply_simp, Hybrid0.HybGame.apply_simp,
    Hybrid.Adv.main.mk_simp] at H ⊢
  apply H
  -- EC: move=> Ob O orcl_ll leaks_ll orclL_ll orclR_ll; islossless.
  intro Ob _ O _ oll leak ll rr
  islossless
  apply @B_ll _ ⟨by fp_finite,by fp_disjoint⟩ _ ⟨by fp_finite,by fp_disjoint⟩
  all_goals first | assumption | (islossless <;> assumption)

end
end Zswap.Security.Specification.FO_TT
