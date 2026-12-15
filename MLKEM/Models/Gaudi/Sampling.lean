import MLKEM.Models.Gaudi.Primitives
import GaudisCrypt.Syntax.Syntax

/-! Sampling.ec. The SHAKE cursor is local to each SampleNTT invocation:
each call in KPKE is immediately preceded by XOF.init. The outer loop has
no fixed limit. CBD uses the functional lift of the bit-counting loop. -/

namespace MLKEM.Models.Gaudi
open GaudisCrypt

variable [Keccak]

module SampleNTT {
  proc sample (rho : Seed, x : Nat, y : Nat) : Poly {
    var cursor : State, block : Bytes 168, aa : Poly, j : Nat, k : Nat, d1 : Nat, d2 : Nat;
    cursor <- initXof $rho $x $y;
    aa <- zeroPoly;
    j <- 0;
    while ($j < 256) {
      cursor, block <- Keccak.shake128Squeeze $cursor;
      k <- 0;
      while (($j < 256) && ($k < 168)) {
        d1, d2 <- candidates $block $k;
        k <- $k + 3;
        if ($d1 < q) {
          aa <- Vector.setIfInBounds $aa $j (Nat.cast $d1);
          j <- $j + 1;
        }
        if (($d2 < q) && ($j < 256)) {
          aa <- Vector.setIfInBounds $aa $j (Nat.cast $d2);
          j <- $j + 1;
        }
      }
    }
    return $aa
  };
}

end MLKEM.Models.Gaudi
