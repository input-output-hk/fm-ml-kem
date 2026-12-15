import GaudisCrypt.Logic.ECConseqFrame

/-! EC's consequence with two Hoare premises. This rule lets a game
proof check the counter invariant and the adversary bound separately. -/
namespace GaudisCrypt

theorem hoare_and {A B C : ProgramState → Prop} {s : Stmt}
    (hB : hoareStmt A s B) (hC : hoareStmt A s C) :
    hoareStmt A s (fun σ => B σ ∧ C σ) :=
  hoareStmt_of_satisfies fun _ h u hu => ⟨hB.satisfies h u hu, hC.satisfies h u hu⟩

end GaudisCrypt
