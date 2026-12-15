import GaudisCrypt.Logic.ConcreteFootprint

/-! A variant of fp_module accepting explicit bounds for closed submodules.
Adapted from GaudisCrypt.Logic.ConcreteFootprint.FpModule.go at 207c0c2.
The inferred footprint can fail on aliased procedures of a cloned oracle.
Use a checked theorem before unfolding the alias. -/
namespace GaudisCrypt.FpModule
open Lean Meta Elab Tactic
partial def goUsing (bounds : Array (TSyntax `term)) (close : TSyntax `tactic) (g : MVarId) (fuel : Nat := 64) (atRoot : Bool := true) :
    TacticM Unit :=
    g.withContext do
  if fuel == 0 then throwError "fp_module_using: gave up"
  let ty ← instantiateMVars (← g.getType)
  let_expr LE.le _ _ L _ := ty | throwError "fp_module: not an inequality:{indentExpr ty}"
  let L ← whnfR L
  let next (stx : TSyntax `tactic) (atRoot' : Bool := atRoot) : TacticM Unit := do
    for g' in ← runOn g stx do goUsing bounds close g' (fuel - 1) atRoot'
  if L.isAppOfArity ``Max.max 4 then
    return ← next (← `(tactic| refine sup_le ?_ ?_))
  if L.isAppOf ``Bot.bot then
    return ← next (← `(tactic| exact bot_le))
  if L.isAppOf ``FVP.fvP_proc then
    let gs ← runOn g close
    unless gs.isEmpty do throwError "fp_module: could not bound{indentExpr L}"
    return
  if L.isAppOf ``FVP.fvP then
    return ← next (← `(tactic|
      show FVP.fvpInductiveFunctionGS.evalMexpr (Module.expression _) ≤ _))
  unless L.isAppOf ``InductiveFunctionGettersSetters.evalMexpr do
    throwError "fp_module: cannot bound{indentExpr L}"
  let e := L.appArg!
  -- a module expression the simp set did not take apart
  let_expr Module.expression _ c := e
    | next (atRoot' := false) (← `(tactic| simp only [evalMexpr_abs, evalMexpr_app, evalMexpr_pair,
        evalMexpr_fst, evalMexpr_snd, evalMexpr_var, evalMexpr_unit, evalMexpr_proc,
        evalMexpr_procHoles, sup_bot_eq, bot_sup_eq]))
  let c ← whnfR c
  if c.isAppOf ``Module.procWithHoles then
    return ← next (atRoot' := false)
      (← `(tactic| refine (evalMexpr_procWithHoles_le _).trans ?_))
  if c.isAppOf ``ModuleExpression.toModule then
    return ← next (atRoot' := false) (← `(tactic| (
      refine (evalMexpr_toModule_le _ _).trans ?_
      try simp only [evalMexpr_abs, evalMexpr_app, evalMexpr_pair, evalMexpr_fst,
        evalMexpr_snd, evalMexpr_var, evalMexpr_unit, evalMexpr_proc, evalMexpr_procHoles,
        sup_bot_eq, bot_sup_eq])))
  -- a closed sub-module with a bound of its own
  if !atRoot then
    for pf in bounds do
      let saved ← saveState
      try
        let r ← withoutRecover <| runOn g (← `(tactic|
          exact LE.le.trans $pf (by fp_sub)))
        if r.isEmpty then return
      catch _ => pure ()
      saved.restore
    if ← subBound g c then return
  -- a named module (a `module`, one of its procedures): unfold it
  let some c' ← unfoldDefinition? c
    | -- an abstract module (a parameter): its footprint must be part of the bound
      let gs ← runOn g (← `(tactic| first
        | exact le_rfl | exact le_sup_of_le_left le_rfl | exact le_sup_of_le_right le_rfl))
      unless gs.isEmpty do throwError "fp_module: cannot unfold{indentExpr c}"
      return
  let L' := mkApp L.appFn! (mkApp e.appFn! c')
  goUsing bounds close (← g.replaceTargetDefEq (← mkAppM ``LE.le #[L', ty.getArg! 3])) (fuel - 1) atRoot

end FpModule

open Lean Elab Tactic in
elab "fp_module_using " "[" bounds:term,+ "]" X:(ppSpace colGt term)? : tactic => do
  let close ← match X with
    | some X => `(tactic| exact (FVP.fvP_proc_le_of_within (X := $X) _ (by within_lens)
        (by within_lens)).trans (by first
          | exact le_rfl
          | (simp only [Footprint.lens_pair]; exact le_rfl)
          | exact le_sup_of_le_right le_rfl
          | (simp only [Footprint.lens_pair]; exact le_sup_of_le_right le_rfl)))
    | none => `(tactic| exact FVP.fvP_proc_le_of_localsOnly _ (by locals_only) (by locals_only) _)
  FpModule.goUsing bounds.getElems close (← getMainGoal)

end GaudisCrypt
