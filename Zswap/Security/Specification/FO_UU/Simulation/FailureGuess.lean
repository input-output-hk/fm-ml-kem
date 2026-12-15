import Zswap.Security.Specification.FO_UU.Simulation.FailureGame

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

def failed (b : Bool) (me : Option plaintext) (sk : pkey × skey) (f : plaintext → randomness) :=
  (me ≠ none ↔ b = true) ∧ (b = true → c2m (m2c (oget me) sk f) sk ≠ me)

omit [Inhabited randomness] [Inhabited pkey] [Inhabited skey] [Inhabited ciphertext]
  [Fintype plaintext] [Inhabited key] [Inhabited K] in
theorem failed_step {b : Bool} {me : Option plaintext} {sk : pkey × skey} {f : plaintext → randomness}
    (h : failed b me sk f) (m : plaintext) :
    let b' := if dec sk.2 (enc (f m) sk.1 m) ≠ some m then true else b
    failed b' (if me = none ∧ b' then some m else me) sk f := by
  cases me <;> cases b <;> simp [failed,c2m,m2c,oget] at * <;> grind

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu}

variable [Countable ciphertext]

-- EC: call(: ={glob H1, glob H2, glob RF, glob RO1E.FunRO, glob RO2.RO, glob CCA, glob UU2} /\ ...).
-- Keep the key pair fixed across all three callbacks.
set_option maxHeartbeats 600000 in
theorem failure_guess (s : pkey × skey) :
    equiv[ A(H2(FunRO),KEMROMx2.CCA.O(H2(FunRO),UU2)).guess (pk,c,k) ~
      A(Counted(H2B(FunRO)),KEMROMx2.CCA.O(Counted(H2B(FunRO)),UU2)).guess (pk,c,k) :
      ={arg} ∧ ={glob A} ∧ ={H1.bad,H2.merr,H2.mtgt,H2.invert,J.RF.m,FunRO.f,RO2.RO.m,
        KEMROMx2.CCA.cstar,KEMROMx2.CCA.sk,UU2.lD} ∧ (§KEMROMx2.CCA.sk{2}).1 = s ∧
        failed §H1.bad{1} §H2.merr{2} s §FunRO.f{2} ==>
      failed §H1.bad{1} §H2.merr{2} s §FunRO.f{2} ] := by
  equiv_proc_to_stmt
  equiv_call (_ : ={H1.bad,H2.merr,H2.mtgt,H2.invert,J.RF.m,FunRO.f,RO2.RO.m,
    KEMROMx2.CCA.cstar,KEMROMx2.CCA.sk,UU2.lD} ∧
    (§KEMROMx2.CCA.sk{2}).1 = s ∧ failed §H1.bad{1} §H2.merr{2} s §FunRO.f{2})
  · equiv_proc; stmt_sp; stmt_if
    · ec_auto
    · stmt_inline*; stmt_sp; stmt_if <;> ec_auto
    · ec_auto
  · equiv_proc; stmt_inline*; ec_auto; ec_progress
  · equiv_proc; stmt_inline*; ec_auto
    have split_get (p : Prop) [Decidable p] (x y : VariableAssignment) :
        (FVP.fvP A).touched_getter.get (if p then x else y) =
        if p then (FVP.fvP A).touched_getter.get x else (FVP.fvP A).touched_getter.get y := by
      split <;> rfl
    simp (disch := fp_disjoint) only [touched_set_of_le_compl, split_get, ite_self]
    ec_prep
    apply failed_step
    assumption
  · ec_auto; ec_progress

end
end Zswap.Security.Specification.FO_UU
