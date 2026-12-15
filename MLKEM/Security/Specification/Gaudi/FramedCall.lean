import GaudisCrypt.Logic.ECCallEquiv

/-! Procedure judgments about an adversary applied to a concrete oracle.
ECCallEquiv leaves these to the frameless rule by default. This opt-in
variant requests the same checked frame as for concrete procedures. -/

namespace GaudisCrypt

open Lean Meta Elab Tactic PRHLWp ECCallEquiv in
elab "equiv_call_framed " h:term : tactic => withMainContext do
  let g ← HoareSplit.hoareSplit 1 (← getMainGoal)
  let ty ← prhlGoal g "equiv_call_framed"
  let M₁ ← lastCallee (ty.getArg! 1)
  let M₂ ← lastCallee (ty.getArg! 2)
  let post := ty.getArg! 3
  let (_, gls) ← ECSim.varsOf #[post]
  let rs ← ECConseqFrame.regionsOf #[post]
  let fr₁ ← Term.exprToSyntax (← frameFor M₁ gls rs)
  let fr₂ ← Term.exprToSyntax (← frameFor M₂ gls rs)
  replaceMainGoal [g]
  let [gp] ← withoutRecover <| g.withContext <| evalTacticAt (← `(tactic| refine
      prhlStmt_seq_call_frame $h $fr₁ $fr₂ ?_)) g
    | throwError "equiv_call_framed requires a proved relational judgment"
  replaceMainGoal [← Judgment.simpArg gp 3 relSimpDecls []]

end GaudisCrypt
