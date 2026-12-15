import MLKEM.Security.Specification.Probability.PlugAndPray
import MLKEM.Security.Specification.Gaudi.ConseqHoare

/-! EasyCrypt theories/encryption/Hybrid.ec. The procedure body there
uses the right oracle before l0 and the left oracle after l0. We follow
the executable tests, which also give the direction of WLR_shift. -/
set_option ec.strict true
namespace MLKEM.Security.Specification.Hybrid
open GaudisCrypt GaudisCrypt.EC

variable {input output inleaks outleaks outputA : Type}
  [Inhabited input] [Inhabited output] [Inhabited inleaks] [Inhabited outleaks]
  [Inhabited outputA]

theory_params where
  q : ℤ
  q_ge0 : 0 ≤ q

module_var Count.c : ℤ
module Count {
  proc init () : Unit {
    Count.c <- 0;
    return ()
  };
  proc incr () : Unit {
    Count.c <- $Count.c + 1;
    return ()
  };
}

moduletype Adv {
  proc main () -> outputA;
}

module AdvCount using (A : Adv) : Adv {
  proc main () : outputA {
    var r : outputA;
    _ <- call Count.init ();
    r <- call A.main ();
    return $r
  };
}

moduletype Orcl {
  proc orcl (m : input) -> output;
}

module OrclCount using (O : Orcl) : Orcl {
  proc orcl (m : input) : output {
    var r : output;
    r <- call O.orcl ($m);
    _ <- call Count.incr ();
    return $r
  };
}

abbrev AdvOrcl := (Orcl (input := input) (output := output)) →ₘ (Adv (outputA := outputA))

moduletype Orclb {
  proc leaks (il : inleaks) -> outleaks;
  proc orclL (m : input) -> output;
  proc orclR (m : input) -> output;
}

module L using (Ob : Orclb) : Orcl {
  proc orcl = Ob.orclL;
}
module R using (Ob : Orclb) : Orcl {
  proc orcl = Ob.orclR;
}

abbrev AdvOrclb := (Orclb (input := input) (output := output) (inleaks := inleaks)
  (outleaks := outleaks)) ×ₘ (Orcl (input := input) (output := output)) →ₘ (Adv (outputA := outputA))

-- Ob is explicit because Gaudi packages both inputs to A as a pair.
module Orcln using (A : AdvOrclb, Ob : Orclb, O : Orcl) : Adv {
  proc main = AdvCount(A(Ob,OrclCount(O))).main;
}
module Ln using (Ob : Orclb, A : AdvOrclb) : Adv {
  proc main = Orcln(A,Ob,L(Ob)).main;
}
module Rn using (Ob : Orclb, A : AdvOrclb) : Adv {
  proc main = Orcln(A,Ob,R(Ob)).main;
}

module_var HybOrcl.l : ℤ
module_var HybOrcl.l0 : ℤ

module HybOrcl using (Ob : Orclb, O : Orcl) : Orcl {
  proc orcl (m : input) : output {
    var r : output;
    if ($HybOrcl.l0 < $HybOrcl.l) {
      r <- call Ob.orclL ($m);
    } else {
      if ($HybOrcl.l0 = $HybOrcl.l) {
        r <- call O.orcl ($m);
      } else {
        r <- call Ob.orclR ($m);
      }
    }
    HybOrcl.l <- $HybOrcl.l + 1;
    return $r
  };
}

module HybGame using (A : AdvOrclb, Ob : Orclb, O : Orcl) : Adv {
  proc main () : outputA {
    var r : outputA;
    HybOrcl.l0 <$ dinter 0 (max 0 (q-1));
    HybOrcl.l <- 0;
    r <- call A(Ob,HybOrcl(Ob,O)).main ();
    return $r
  };
}

module HybGameFixed using (A : AdvOrclb, Ob : Orclb, O : Orcl) {
  proc work (x : ℤ) : outputA {
    var r : outputA;
    HybOrcl.l <- 0;
    HybOrcl.l0 <- $x;
    r <- call A(Ob,HybOrcl(Ob,O)).main ();
    return $r
  };
}

end MLKEM.Security.Specification.Hybrid
