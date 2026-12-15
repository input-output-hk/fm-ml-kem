import GaudisCrypt.Logic.PHoareWp
import GaudisCrypt.Syntax.Syntax

/-! A skip closer for an exact pHoare call with a fixed global memory.
Generalizing §allGlobals before simplifying a call can leave a second
occurrence of the same memory behind in the call condition. Use the
ordinary skip rule and simplify the lens updates before generalization. -/

namespace GaudisCrypt

/-- Close a skip goal using the precondition at the same memory. -/
macro "phoare_skip_globals" : tactic =>
  `(tactic| (
    rw [phoareStmt_skip_iff]
    intro σ h
    simp at h
    simp [h, Lens.set_get, Lens.get_of_disjoint_set]))

end GaudisCrypt
