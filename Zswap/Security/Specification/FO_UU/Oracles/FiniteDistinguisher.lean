import Zswap.Security.Specification.FO_UU.Oracles.FiniteOracle

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

moduletype FinTest {
  proc distinguish () -> Bool;
}

abbrev FinD := (@Oracle plaintext randomness) →ₘ FinTest

module FinMain using (O : @Oracle plaintext randomness, D : FinD) {
  proc main () : Bool {
    var b : Bool;
    _ <- call O.init ();
    b <- call D(O).distinguish ();
    return $b
  };
}

@[fp_bound] theorem fvP_GenFinRO : FVP.fvP GenFinRO ≤ ⊥ := by fp_module
@[fp_bound] theorem fvP_FunRO : FVP.fvP FunRO ≤ FunRO.f.footprint := by fp_module FunRO.f
@[fp_bound] theorem fvP_RO1 : FVP.fvP RO1.RO.asRO ≤ RO1.RO.m.footprint := by fp_module RO1.RO.m
@[fp_bound] theorem fvP_LRO1 : FVP.fvP RO1.LRO ≤ RO1.RO.m.footprint := by fp_module RO1.RO.m

@[fp_bound] theorem fvP_FunRO_init : FVP.fvP FunRO.init ≤ FunRO.f.footprint := by fp_module FunRO.f
@[fp_bound] theorem fvP_FunRO_get : FVP.fvP FunRO.get ≤ FunRO.f.footprint := by fp_module FunRO.f

def tabulated (m : FMap plaintext randomness) (f : plaintext → randomness) : Prop :=
  ∀ x, FMap.dom m x ∧ oget (FMap.get m x) = f x

section
declare module D <: FinD {-RO1.RO.m,-RO1.FRO.m,-FunRO.f}

module D' using (O : RO1.RO_T) {
  proc distinguish = FinMain(GenFinRO(O),D).main;
}

@[fp_bound] theorem fvP_D' : FVP.fvP D'.distinguish ≤ FVP.fvP D := by fp_module

variable [Countable randomness]
theorem RO_LFinRO_D (mem : VariableAssignment) :
    Pr[ FinMain(RO1.RO.asRO,D).main () @ &mem : §res ] =
    Pr[ FinMain(GenFinRO(RO1.LRO),D).main () @ &mem : §res ] := by
  -- EC: call (_: ={glob RO}); ... by apply RO_LFinRO_init.
  byequiv
  equiv_proc
  equiv_call (_ : ={RO1.RO.m})
  · equiv_proc_to_stmt; equiv_call RO_LFinRO_init; ec_auto; ec_progress
  · equiv_proc; ec_auto
  equiv_call RO_LFinRO_init
  ec_auto

theorem FinRO_FunRO_D (mem : VariableAssignment) :
    Pr[ FinMain(GenFinRO(RO1.RO.asRO),D).main () @ &mem : §res ] =
    Pr[ FinMain(FunRO,D).main () @ &mem : §res ] := by
  -- EC: call (_: ={RO.m} /\ (forall x, x \in RO.m){1}).
  byequiv
  equiv_proc
  equiv_call (_ : tabulated §RO1.RO.m{1} §FunRO.f{2})
  · simp only [FunRO]; equiv_proc_to_stmt; equiv_call GFinRO_RO_init
    ec_auto; ec_prep; unfold tabulated at *; grind
  · simp only [FunRO]; equiv_proc_to_stmt; equiv_call GFinRO_RO_get
    ec_auto; ec_prep; unfold tabulated at *; grind
  simp only [FunRO]
  equiv_call GFinRO_RO_init
  ec_auto; ec_prep; unfold tabulated at *; grind

theorem pr_RO_FunRO_D (mem : VariableAssignment) :
    Pr[ FinMain(RO1.RO.asRO,D).main () @ &mem : §res ] =
    Pr[ FinMain(FunRO,D).main () @ &mem : §res ] := by
  rw [RO_LFinRO_D mem, ← FinRO_FunRO_D mem]
  -- EC: rewrite equiv[{1} 1 -(RO_LRO_D D' dout_ll)].
  symm
  byequiv
  have H := RO1.FullEager.RO_LRO_D D'.distinguish (fun _ => randd_ll)
  simp only [D'.distinguish.apply_simp] at H
  refine prhlProc_conseq H ?_ ?_
  · rintro _ _ _ _ h; simp_all
  · rintro _ _ _ _ h; simp_all

end
end Zswap.Security.Specification.FO_UU
