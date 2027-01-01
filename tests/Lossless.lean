import GaudisCrypt.Logic.PHoareRnd

/-! A lossless abstract oracle can be called in either level of a nested
conditional. This exercises the tactic without the ML-KEM definitions. -/

-- Direct invocations of Lean do not inherit Gaudí's Lake option.
set_option backward.isDefEq.respectTransparency.types false
set_option ec.strict true
namespace MLKEM.Tests.Lossless
open GaudisCrypt GaudisCrypt.EC

abbrev Oracle := procmod () → Bool

module Nested using (O : Oracle) {
  proc main (b : Bool) : Bool {
    var r : Bool;
    if ($b) {
      r <- call O ();
      if ($r) {
        r <- call O ();
      } else {
        r <- false;
      }
    } else {
      r <- true;
    }
    return $r
  };
}

theorem nested_ll (O : Oracle) (h : O.procedure.IsLossless) :
    (Module.app Nested.main O).procedure.IsLossless := by
  islossless
  · exact h
  · exact h

end MLKEM.Tests.Lossless
