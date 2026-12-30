import MLKEM.Security.Specification.FO_UU.Oracles.FiniteOracle

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

moduletype FinTest {
  proc distinguish () -> Bool;
}

abbrev FinD := (@Oracle plaintext randomness) →ₘ FinTest

moduletype FiniteGame {
  proc main () -> Bool;
}

module FinMain using (O : @Oracle plaintext randomness, D : FinD) : FiniteGame {
  proc main () : Bool {
    var b : Bool;
    _ <- call O.init ();
    b <- call D(O).distinguish ();
    return $b
  };
}

def tabulated (m : FMap plaintext randomness) (f : plaintext → randomness) : Prop :=
  ∀ x, FMap.dom m x ∧ oget (FMap.get m x) = f x

section
declare module D <: FinD {-RO1.RO.m,-RO1.FRO.m,-FunRO.f}

module D' using (O : RO1.RO_T) : FinTest {
  proc distinguish = FinMain(GenFinRO(O),D).main;
}

variable [Countable randomness]
theorem RO_LFinRO_D (mem : VariableAssignment) :
    Pr[ FinMain(RO1.RO.asRO,D).main () @ &mem : §res ] =
    Pr[ FinMain(GenFinRO(RO1.LRO),D).main () @ &mem : §res ] := by
  -- EC: call (_: ={glob RO}); ... by apply RO_LFinRO_init.
  byequiv
  equiv_proc
  equiv_call (_ : ={RO1.RO.m})
  · equiv_proc_to_stmt; equiv_call RO_LFinRO_init; equiv_auto; ec_progress
  · equiv_proc; equiv_auto
  equiv_call RO_LFinRO_init
  equiv_auto

theorem FinRO_FunRO_D (mem : VariableAssignment) :
    Pr[ FinMain(GenFinRO(RO1.RO.asRO),D).main () @ &mem : §res ] =
    Pr[ FinMain(FunRO,D).main () @ &mem : §res ] := by
  -- EC: call (_: ={RO.m} /\ (forall x, x \in RO.m){1}).
  byequiv
  equiv_proc
  equiv_call (_ : tabulated §RO1.RO.m{1} §FunRO.f{2})
  · simp only [FunRO]; equiv_proc_to_stmt; equiv_call GFinRO_RO_init
    equiv_auto; ec_prep; unfold tabulated at *; grind
  · simp only [FunRO]; equiv_proc_to_stmt; equiv_call GFinRO_RO_get
    equiv_auto; ec_prep; unfold tabulated at *; grind
  simp only [FunRO]
  equiv_call GFinRO_RO_init
  equiv_auto; ec_globs; ec_progress

theorem pr_RO_FunRO_D (mem : VariableAssignment) :
    Pr[ FinMain(RO1.RO.asRO,D).main () @ &mem : §res ] =
    Pr[ FinMain(FunRO,D).main () @ &mem : §res ] := by
  rw [RO_LFinRO_D mem, ← FinRO_FunRO_D mem]
  -- EC: rewrite equiv[{1} 1 -(RO_LRO_D D' dout_ll)].
  symm
  have H := RO1.FullEager.RO_LRO_D(D'.distinguish) (fun _ => randd_ll)
  simp only [D'.distinguish.apply_simp] at H
  byequiv H

end
end MLKEM.Security.Specification.FO_UU
