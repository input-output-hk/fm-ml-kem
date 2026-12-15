import Zswap.Security.Specification.Instantiation.Generators.CBD2Distribution

/-! MLKEMSecurity.ec, kg_prg_bound and enc_prg_bound.
The three experiments share the same trial on coefficient-domain triples. -/

set_option ec.strict true
namespace Zswap.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Models.Gaudi
open scoped Classical

variable [p : Models.Gaudi.Params] [Keccak]

module LastBlock {
  proc sample (_i : UInt8) : Poly {
    var x : Poly;
    x <$ shortPoly;
    return $x
  };
}

module Trials using (T : Trial) {
  proc real () : Bool {
    var d : Seed, s : PolyVec, e : PolyVec, coins : Seed, b : Bool;
    d <$ srand;
    Noise.PRF.k <- (gCoinsDS $d).2;
    s <- call Direct.vec ((0 : Nat));
    e <- call Direct.vec (kvec);
    coins <$ srand;
    b <- call T.test (((gCoinsDS $d).1,$s,$e), prgEnc $coins);
    return $b
  };
  proc seed () : Bool {
    var rho : Seed, s : PolyVec, e : PolyVec, coins : Seed, b : Bool;
    rho <$ srand;
    Noise.PRF.k <$ srand;
    s <- call Direct.vec ((0 : Nat));
    e <- call Direct.vec (kvec);
    coins <$ srand;
    b <- call T.test (($rho,$s,$e), prgEnc $coins);
    return $b
  };
  proc mid () : Bool {
    var x : Reply, s : PolyVec, e : PolyVec, coins : Seed, b : Bool;
    x <$ dRO;
    s <- call Single.vec ((0 : Nat));
    e <- call Single.vec (kvec);
    coins <$ srand;
    b <- call T.test ((($x).1,$s,$e), prgEnc $coins);
    return $b
  };
  proc coins () : Bool {
    var r : PolyVec, e1 : PolyVec, rho : Seed, s : PolyVec, e : PolyVec, b : Bool;
    Noise.PRF.k <$ srand;
    r <- call Direct.vec ((0 : Nat));
    e1 <- call Direct.vec (kvec);
    rho <$ srand;
    s <$ shortVec;
    e <$ shortVec;
    b <- call T.test (($rho,$s,$e), ($r,$e1,noise 2 $Noise.PRF.k (2*kvec)));
    return $b
  };
  proc ideal () : Bool {
    var r : PolyVec, e1 : PolyVec, e2 : Poly, rho : Seed, s : PolyVec, e : PolyVec, b : Bool;
    r <- call Single.vec ((0 : Nat));
    e1 <- call Single.vec (kvec);
    e2 <- call LastBlock.sample ((2*kvec).toUInt8);
    rho <$ srand;
    s <$ shortVec;
    e <$ shortVec;
    b <- call T.test (($rho,$s,$e), ($r,$e1,$e2));
    return $b
  };
}

@[fp_bound] theorem sampler_prf_fp : FVP.fvP (Sampler(Noise.PRF).vec) ≤ Noise.PRF.k.footprint := by
  fp_module Noise.PRF.k

-- The guard reads the nonce from the unchanged local part of the state.
macro "within_sampler" : tactic =>
  `(tactic| (
    run_tac Lean.Elab.Tactic.liftMetaTactic (stmtPredSplit ``StmtWithHoles.Within ·)
    all_goals first
      | (intro g σ h
         simp_reads
         rw [decide_eq_decide]
         simp only [h]
         exact Iff.rfl)
      | within_lens))

open Lean Elab Tactic in
elab "fp_sampler " X:term : tactic => do
  let close ← `(tactic| exact FVP.fvP_proc_le_of_within (X := $X) _
    (by within_sampler) (by within_sampler))
  FpModule.go close (← getMainGoal)

@[fp_bound] theorem sampler_rf_fp : FVP.fvP (Sampler(Noise.RF).vec) ≤ Noise.RF.m.footprint := by
  fp_sampler Noise.RF.m

@[fp_bound] theorem direct_fp : FVP.fvP Direct.vec ≤ Noise.PRF.k.footprint := by
  fp_module Noise.PRF.k

theorem sampler_direct (s : Nat) (hs : s ≤ kvec) :
    equiv[ Sampler(Noise.PRF).vec ~ Direct.vec :
      ={arg, Noise.PRF.k} ∧ §arg{1} = s ==> ={res, Noise.PRF.k} ] := by
  intro a b m n h
  exact sampler_real s (Noise.PRF.k.get m) hs a b m n ⟨h.1,h.2,rfl⟩

-- Only the trial state needs framing across the first sampler call.
open Lean Elab Tactic in
elab "trial_call " T:ident h:term:max : tactic => withMainContext do
    let g ← HoareSplit.hoareSplit 1 (← Lean.Elab.Tactic.getMainGoal)
    let ty ← PRHLWp.prhlGoal g "trial_call"
    let lhs ← ECCallEquiv.lastCallee (ty.getArg! 1)
    let rhs ← ECCallEquiv.lastCallee (ty.getArg! 2)
    let t ← Lean.Elab.Term.exprToSyntax lhs
    let u ← Lean.Elab.Term.exprToSyntax rhs
    Lean.Elab.Tactic.replaceMainGoal [g]
    Lean.Elab.Tactic.evalTactic (← `(tactic| refine prhlStmt_seq_call_frame $h
      (Module.Proc.frame_glob (M := $t) (FVP.fvP $T) (by fp_finite) (by fp_disjoint))
      (Module.Proc.frame_glob (M := $u) (FVP.fvP $T) (by fp_finite) (by fp_disjoint)) ?_))

declare module T <: Trial {-Noise.RF.m, -Noise.PRF.k}

set_option ec.frameWrites false
theorem hs_real (mem : VariableAssignment) :
    Pr[ HS.IND(HS.PRGr,B_HS_KG(T)).main () @ &mem : §res ] =
    Pr[ Trials(T).real () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 0; stmt_inline{1} 0
  stmt_wp; equiv_call (_ : True); equiv_rnd;
  equiv_call (sampler_direct kvec le_rfl)
  trial_call T (sampler_direct 0 (Nat.zero_le _))
  ec_auto; ec_prep
  have he : HS.prg = gCoinsDS := rfl
  simp only [he]; grind

theorem kg_ideal (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.RF,(B_PRF_KG T)).main () @ &mem : §res ] =
    Pr[ Trials(T).mid () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 0; stmt_inline{1} 0
  stmt_wp; equiv_call (_ : True); equiv_rnd;
  equiv_call (sampler_rf kvec le_rfl)
  equiv_call (sampler_rf 0 (Nat.zero_le _))
  ec_auto; ec_prep
  refine ⟨by simp [freshFrom,FMap.mem_empty], ?_⟩
  simp only [Nat.zero_add]
  grind

theorem hs_ideal (mem : VariableAssignment) :
    Pr[ HS.IND(HS.PRGi,B_HS_KG(T)).main () @ &mem : §res ] =
    Pr[ Trials(T).seed () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 0; stmt_inline{1} 0
  stmt_wp; equiv_call (_ : True); equiv_rnd;
  equiv_call (sampler_direct kvec le_rfl)
  trial_call T (sampler_direct 0 (Nat.zero_le _))
  stmt_wp; equiv_rnd_dprod; ec_auto; ec_progress

omit p [Keccak] in
theorem dRO_fst : (dRO >>= fun x => pure x.1) = srand := by
  apply SubProbability.ext_of_expected
  intro F
  simp only [dRO, dprod, SubProbability.expected_bind, expected_pure]
  apply congrArg srand.expected
  funext x
  have h : srand.1 Set.univ = 1 := srand_ll
  simp [SubProbability.expected, h]

theorem kg_real (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.PRF,(B_PRF_KG T)).main () @ &mem : §res ] =
    Pr[ Trials(T).seed () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 0; stmt_inline{1} 0
  stmt_swap{2} 2 -1
  stmt_wp; equiv_call (_ : True); equiv_rnd;
  equiv_call (sampler_direct kvec le_rfl)
  trial_call T (sampler_direct 0 (Nat.zero_le _))
  equiv_rnd Prod.fst; ec_auto; ec_prep
  exact ⟨dRO_fst, by grind⟩

@[fp_bound] theorem rf_oracle_fp : FVP.fvP Noise.RF ≤ Noise.RF.m.footprint := by
  fp_sampler Noise.RF.m

theorem last_rf :
    equiv[ Noise.RF.f ~ LastBlock.sample :
      §arg{1} = (2*kvec).toUInt8 ∧ freshFrom §Noise.RF.m{1} (kvec+kvec) ==>
      samplePolyCBD 2 §res{1} = §res{2} ] := by
  equiv_proc; stmt_rcondt{1} 1
  · ec_auto; ec_prep
    rename_i h
    exact h _ (by omega) le_rfl
  · stmt_wp; equiv_rnd (samplePolyCBD 2); ec_auto; ec_prep
    exact ⟨rfl,fun _ => by simp [oget]⟩

theorem enc_ideal (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.RF,(B_PRF_ENC T)).main () @ &mem : §res ] =
    Pr[ Trials(T).ideal () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 0; stmt_inline{1} 0
  stmt_wp; equiv_call (_ : True); equiv_rnd; equiv_rnd; equiv_rnd;
  equiv_call last_rf
  equiv_call (sampler_rf kvec le_rfl)
  equiv_call (sampler_rf 0 (Nat.zero_le _))
  ec_auto; ec_prep
  refine ⟨by simp [freshFrom,FMap.mem_empty], ?_⟩
  simp only [Nat.zero_add]
  grind

theorem enc_real (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.PRF,(B_PRF_ENC T)).main () @ &mem : §res ] =
    Pr[ Trials(T).coins () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 0; stmt_inline{1} 0; stmt_inline{1} 2
  stmt_wp; equiv_call (_ : True); equiv_rnd; equiv_rnd; equiv_rnd; stmt_wp
  trial_call T (sampler_direct kvec le_rfl)
  trial_call T (sampler_direct 0 (Nat.zero_le _))
  ec_auto; ec_prep
  have hn : (2*kvec).toUInt8.toNat = 2*kvec := by
    have := kvec_le4
    simp only [Nat.toUInt8]
    exact Nat.mod_eq_of_lt (by omega)
  have he : Noise.F = fun key x => prf 2 key x.toNat := rfl
  simp only [he, hn, noise]
  grind

theorem mid_eq (h : EtaVals) (mem : VariableAssignment) :
    Pr[ Trials(T).mid () @ &mem : §res ] =
    Pr[ Trials(T).coins () @ &mem : §res ] := by
  byequiv; equiv_proc; stmt_inline*
  stmt_swap{1} 8 -7
  equiv_call (_ : True)
  stmt_wp; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp; equiv_rnd Prod.fst; ec_auto; ec_prep
  refine ⟨dRO_fst,?_⟩
  simp only [prgEnc, h.1, h.2]
  grind

/-- The two inequalities of MLKEMSecurity.ec, with the same middle game. -/
def trialBounds (mem : VariableAssignment) (k e : ℝ) : Prop :=
  |Pr[ Trials(T).real () @ &mem : §res ] - Pr[ Trials(T).mid () @ &mem : §res ]| ≤ k ∧
  |Pr[ Trials(T).mid () @ &mem : §res ] - Pr[ Trials(T).ideal () @ &mem : §res ]| ≤ e

theorem kg_prg_bound (mem : VariableAssignment) (hs prf : ℝ)
    (bounds : generatorBounds T mem hs prf) :
    |Pr[ Trials(T).real () @ &mem : §res ] - Pr[ Trials(T).mid () @ &mem : §res ]| ≤ hs + prf := by
  obtain ⟨hb,hk,_⟩ := bounds
  rw [hs_real T, hs_ideal T] at hb
  rw [kg_real T, kg_ideal T] at hk
  exact (abs_sub_le _ _ _).trans (add_le_add hb hk)

theorem enc_prg_bound (h : EtaVals) (mem : VariableAssignment) (hs prf : ℝ)
    (bounds : generatorBounds T mem hs prf) :
    |Pr[ Trials(T).mid () @ &mem : §res ] - Pr[ Trials(T).ideal () @ &mem : §res ]| ≤ prf := by
  have he := bounds.2.2
  rw [enc_real T, enc_ideal T, ← mid_eq T h] at he
  exact he

theorem trial_bounds (h : EtaVals) (mem : VariableAssignment) (hs prf : ℝ)
    (bounds : generatorBounds T mem hs prf) : trialBounds T mem (hs + prf) prf :=
  ⟨kg_prg_bound T mem hs prf bounds, enc_prg_bound T h mem hs prf bounds⟩

end Zswap.Security.Specification.Formosa
