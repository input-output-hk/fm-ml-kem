import MLKEM.Security.Specification.FO_TT.Match.MatchGames

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

noncomputable abbrev matchVars : Finset VariableName := by
  ec_region RO.RO.m, Orclb1.bad, RO.FRO.m, H_bad_.c

section
variable (HA : Hybrid0.AdvOrclb) [Module.Declared HA matchVars]
variable (Z : Module.Varset) [Module.Declared Z matchVars]
variable [Countable randomness] [Countable pkey] [Countable skey] [Countable ciphertext]

attribute [local ec_random] randd_ll dout_ll

-- This proof includes both oracle comparisons and the four up-to-bad callbacks.
set_option maxHeartbeats 900000 in
theorem HA_bad1 (mem : VariableAssignment)
    (HA_ll : ∀ (Ob <: Hybrid0.Orclb {-HA,-Z}), ∀ (O <: Hybrid0.Orcl {-HA,-Z}),
      islossless O.orcl → islossless Ob.leaks → islossless Ob.orclL → islossless Ob.orclR →
      islossless HA(Ob,O).main) :
    Pr[ HA(Orclb,Hybrid0.L(Orclb)).main () @ &mem : §res ] ≤
    Pr[ HA(Orclb,Hybrid0.R(Orclb)).main () @ &mem : §res ] +
    Pr[ H_bad_(HA(Orclb,Hybrid0.R(Orclb1))).main () @ &mem : §Orclb1.bad ] := by
  -- EC: have <- : Pr[H_bad(HA).main() @ &m : res] = Pr[HA(Orclb,R(Orclb)).main() @ &m : res].
  have match_games :
      Pr[ H_bad_(HA(Orclb,Hybrid0.R(Orclb1))).main () @ &mem : §res ] =
      Pr[ HA(Orclb,Hybrid0.R(Orclb)).main () @ &mem : §res ] := by
    -- EC: (* We need lazy/eager *)
    trans Pr[ HA(Orclb_(RO.RO.asRO),Hybrid0.R(Orclb2(RO.RO.asRO))).main () @ &mem : §res ]
    · -- EC: byequiv => //.
      -- EC: proc *; inline{1} 1; wp.
      byequiv (_ : ={glob HA, RO.RO.m} ==> ={res})
      equiv_proc_to_stmt; stmt_inline{1} 0; stmt_wp
      -- EC: sim (Orclb1.orclR ~ Orclb2(RO.RO).orclR : ={RO.RO.m}).
      equiv_call (_ : ={RO.RO.m})
      · equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
        equiv_auto; ec_prep
      · equiv_proc; stmt_inline*; stmt_if
        · ec_progress
        all_goals equiv_auto
      · equiv_proc; stmt_inline*; equiv_auto
      · equiv_proc; equiv_auto
      · equiv_auto
    -- EC: by byequiv(RO_LRO_D (D(HA)) _) => // *; apply randd_ll.
    rw [D_lazy mem]
    -- EC: sim (: ={glob RO.RO}).
    byequiv (_ : ={glob HA, RO.RO.m} ==> ={res})
    equiv_proc_to_stmt; equiv_call (_ : ={RO.RO.m})
    · equiv_proc; stmt_inline*; equiv_auto
    · equiv_proc; stmt_inline*; stmt_if
      · ec_progress
      all_goals equiv_auto
    · equiv_proc; stmt_inline*; equiv_auto
    · equiv_proc; equiv_auto
    · equiv_auto
  rw [← match_games]; clear match_games
  -- EC: byequiv => //. proc *; inline{2} 1.
  byequiv
  equiv_proc_to_stmt; stmt_inline{2} 0; stmt_wp
  -- EC: wp; call (: Orclb1.bad, ={glob Orclb}).
  equiv_call (_ : §Orclb1.bad, ={RO.RO.m}, True) (lossless := HA_ll)
  case pre => equiv_auto; ec_progress
  case oracle =>
    equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    equiv_auto; ec_close
  -- EC: by move=> *; islossless.
  case left => islossless
  case right_ll => islossless
  case right =>
    phoare_conseq (by islossless) (by hoare_proc; stmt_inline*; hoare_auto)
  -- EC: by sim />. The three shared callbacks preserve bad.
  case oracle =>
    equiv_proc; stmt_inline*; stmt_if
    · ec_progress
    all_goals equiv_auto
  case oracle =>
    equiv_proc; stmt_inline*; equiv_auto
  case oracle =>
    equiv_proc; equiv_auto
  all_goals try (solve | islossless)
  all_goals phoare_conseq (by islossless) (by
    hoare_proc
    try stmt_inline*
    hoare_auto)

end
end MLKEM.Security.Specification.FO_TT
