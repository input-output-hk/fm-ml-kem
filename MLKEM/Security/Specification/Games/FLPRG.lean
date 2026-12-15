import MLKEM.Security.Specification.Games.PKE_ROM

/-! FLPRG.eca. A fixed-length stateless PRG experiment. The ideal
generator ignores the input but IND still samples it. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FLPRG
open GaudisCrypt GaudisCrypt.EC

variable {seed output : Type} [Inhabited seed] [Inhabited output]

theory_params where
  prg : seed → output
  dseed : SubProbability seed
  dout : SubProbability output

moduletype RG {
  proc get (sd : seed) -> output;
}

moduletype Distinguisher {
  proc distinguish (x : output) -> Bool;
}

module IND using (PRG : RG, D : Distinguisher) {
  proc main () : Bool {
    var b : Bool, sd : seed, x : output;
    sd <$ dseed;
    x <- call PRG.get ($sd);
    b <- call D.distinguish ($x);
    return $b
  };
}

module PRGr : RG {
  proc get (sd : seed) : output {
    var r : output;
    r <- prg $sd;
    return $r
  };
}

module PRGi : RG {
  proc get (_sd : seed) : output {
    var r : output;
    r <$ dout;
    return $r
  };
}

end MLKEM.Security.Specification.FLPRG
