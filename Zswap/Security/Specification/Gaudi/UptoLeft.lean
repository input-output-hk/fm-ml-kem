import GaudisCrypt.Logic.ECCallUpto

/-! Split the remaining one-sided preservation obligation of an
up-to-bad call using the same oracle decomposition as equiv_call. -/
namespace GaudisCrypt
open Lean Meta Elab Tactic ECCall in
elab "upto_left_oracles" : tactic => withMainContext do
  let g ← getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some cast := ty.find? (·.isAppOf ``GaudisCrypt.Module.cast)
    | throwError "expected the left oracle preservation obligation"
  let O := cast.appArg!
  let cs ← components (← inferType O) O false
  let ps := (← cs.mapM fun (C,X) => procsOf C X).flatten
  let gs ← splitHoles g ps.size
  let mut result := #[]
  for h in gs, p in ps do
    let [h] ← evalTacticAt (← `(tactic| intro _ _)) h
      | throwError "expected state and failure condition"
    result := result.push (← niceGoal h O p p)
  replaceMainGoal result.toList

end GaudisCrypt
