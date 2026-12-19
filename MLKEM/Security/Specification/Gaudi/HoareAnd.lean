import GaudisCrypt.Logic.ECConseq

/-! EC's consequence with two Hoare premises. This rule lets a game
proof check the counter invariant and the adversary bound separately. -/
namespace GaudisCrypt

theorem hoare_and {A B C : ProgramState → Prop} {s : Stmt}
    (hB : hoareStmt A s B) (hC : hoareStmt A s C) :
    hoareStmt A s (fun σ => B σ ∧ C σ) :=
  hoareStmt_of_satisfies fun _ h u hu => ⟨hB.satisfies h u hu, hC.satisfies h u hu⟩

/-- EC's two postconditions for the same statement and precondition.
Gaudi's consequence rule takes care of the frame and the postcondition.
The two triples can then be proved independently. -/
macro "hoare_conseq" " (" ": " "_" " ==> " Q:term ")" " (" ": " "_" " ==> " R:term ")" : tactic =>
  `(tactic| (
    hoare_conseq (: _ ==> $Q ∧ $R)
    case' judgment => apply hoare_and))

end GaudisCrypt
