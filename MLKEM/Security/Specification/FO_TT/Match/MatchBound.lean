import MLKEM.Security.Specification.FO_TT.Match.MatchGames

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
declare module HA <: Hybrid0.AdvOrclb {-RO.RO.m, -Orclb1.bad, -RO.FRO.m, -H_bad_.c} with glob RA
variable [Countable randomness] [Countable pkey] [Countable skey] [Countable ciphertext]

theorem match_eager (mem : VariableAssignment) :
    Pr[ H_bad_(HA(Orclb,Hybrid0.R(Orclb1))).main () @ &mem : §res ] =
    Pr[ HA(Orclb_(RO.RO.asRO),Hybrid0.R(Orclb2(RO.RO.asRO))).main () @ &mem : §res ] := by
  -- EC: proc *; inline{1} 1; wp.
  byequiv (_ : ={glob HA, RO.RO.m} ==> ={res})
  equiv_proc_to_stmt; stmt_inline{1} 0; stmt_wp
  -- EC: sim (Orclb1.orclR ~ Orclb2(RO.RO).orclR : ={RO.RO.m}).
  equiv_call (_ : ={RO.RO.m})
  · equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [touched_set_of_le_compl]
    ec_auto; ec_prep
  · equiv_proc; stmt_inline*; stmt_if <;> ec_auto
  · equiv_proc; stmt_inline*; ec_auto
  · equiv_proc; ec_auto
  · ec_auto

theorem match_lazy (mem : VariableAssignment) :
    Pr[ HA(Orclb_(RO.LRO),Hybrid0.R(Orclb2(RO.LRO))).main () @ &mem : §res ] =
    Pr[ HA(Orclb,Hybrid0.R(Orclb)).main () @ &mem : §res ] := by
  -- EC: sim (: ={glob RO.RO}).
  byequiv (_ : ={glob HA, RO.RO.m} ==> ={res})
  equiv_proc_to_stmt; equiv_call (_ : ={RO.RO.m})
  · equiv_proc; stmt_inline*; ec_auto
  · equiv_proc; stmt_inline*; stmt_if <;> ec_auto
  · equiv_proc; stmt_inline*; ec_auto
  · equiv_proc; ec_auto
  · ec_auto

attribute [local ec_random] randd_ll dout_ll

-- The up-to-bad call generates obligations for four oracle procedures.
set_option maxHeartbeats 600000 in
theorem HA_bad1 (mem : VariableAssignment)
    (HA_ll : ∀ (Ob <: Hybrid0.Orclb {-RA}), ∀ (O <: Hybrid0.Orcl {-RA}),
      islossless O.orcl → islossless Ob.leaks → islossless Ob.orclL → islossless Ob.orclR →
      islossless HA(Ob,O).main) :
    Pr[ HA(Orclb,Hybrid0.L(Orclb)).main () @ &mem : §res ] ≤
    Pr[ HA(Orclb,Hybrid0.R(Orclb)).main () @ &mem : §res ] +
    Pr[ H_bad_(HA(Orclb,Hybrid0.R(Orclb1))).main () @ &mem : §Orclb1.bad ] := by
  -- EC: have <- : Pr[H_bad(HA).main() @ &m : res] = ...
  rw [← match_lazy mem, ← D_lazy mem, ← match_eager mem]
  -- EC: byequiv => //. proc *; inline{2} 1.
  byequiv
  equiv_proc_to_stmt; stmt_inline{2} 0; stmt_wp
  -- EC: wp; call (: Orclb1.bad, ={glob Orclb}).
  equiv_call (_ : §Orclb1.bad, ={RO.RO.m}, True)
  case ll => exact HA_ll
  case pre => ec_auto; ec_progress
  case oracle =>
    equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [touched_set_of_le_compl]
    ec_auto; ec_progress
  -- EC: by move=> *; islossless.
  case left => islossless
  case right_ll => islossless
  case right =>
    apply phoareProc_eq_one_of_hoare_lossless (by islossless)
    hoare_proc; stmt_inline*; ec_auto
  -- EC: by sim />. The three shared callbacks preserve bad.
  case oracle =>
    equiv_proc; stmt_inline*; stmt_if <;> ec_auto
  case oracle =>
    equiv_proc; stmt_inline*; ec_auto
  case oracle =>
    equiv_proc; ec_auto
  all_goals try (solve | islossless)
  all_goals apply phoareProc_eq_one_of_hoare_lossless (by islossless)
  all_goals hoare_proc; try stmt_inline*
  all_goals ec_auto

end
end MLKEM.Security.Specification.FO_TT
