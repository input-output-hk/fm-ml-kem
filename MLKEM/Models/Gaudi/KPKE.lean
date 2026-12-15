import MLKEM.Models.Gaudi.Sampling

/-! KPKE.ec. The two matrix loops share a Gaudi procedure, with the
index order made explicit. Noise vectors use the functional CBD sampler.
Vector construction assigns nonce start+i to component i. -/

namespace MLKEM.Models.Gaudi
open GaudisCrypt

variable [Params] [Keccak]

module KPKE {
  proc matrix (rho : Seed, transpose : Bool) : PolyMat {
    var a : PolyMat, i : Nat, j : Nat, c : Poly;
    a <- zeroMat;
    i <- 0;
    while ($i < kvec) {
      j <- 0;
      while ($j < kvec) {
        if ($transpose) {
          c <- call SampleNTT.sample ($rho, $i, $j);
        } else {
          c <- call SampleNTT.sample ($rho, $j, $i);
        }
        a <- setEntry $a $i $j $c;
        j <- $j + 1;
      }
      i <- $i + 1;
    }
    return $a
  };

  proc keygen (coins : Seed) : (PublicKey × PKVec) {
    var rho : Seed, sigma : Seed, a : PolyMat, s : PolyVec, e : PolyVec, t : PolyVec;
    rho, sigma <- gCoinsDS $coins;
    a <- call KPKE.matrix ($rho, false);
    s <- nttv (noiseVec eta1 $sigma 0);
    e <- nttv (noiseVec eta1 $sigma kvec);
    t <- vecAdd (nttMmul $a $s) $e;
    return ((encode12Vec $t, $rho), encode12Vec $s)
  };

  proc encrypt (pk : PublicKey, m : Seed, coins : Seed) : Ciphertext {
    var tv : PKVec, rho : Seed, that : PolyVec, aT : PolyMat, rhat : PolyVec,
      e1 : PolyVec, e2 : Poly, u : PolyVec, v : Poly;
    tv, rho <- $pk;
    that <- decode12Vec $tv;
    aT <- call KPKE.matrix ($rho, true);
    rhat <- nttv (noiseVec eta1 $coins 0);
    e1 <- noiseVec eta2 $coins kvec;
    e2 <- noise eta2 $coins (2 * kvec);
    u <- vecAdd (invnttv (nttMmul $aT $rhat)) $e1;
    v <- polyAdd (polyAdd (invntt (nttDotp $that $rhat)) $e2) (decode1 $m);
    return (encodeU $u, encodeV $v)
  };

  proc decrypt (sk : PKVec, cph : Ciphertext) : Seed {
    var c1 : CtVec, c2 : CtPoly, u : PolyVec, v : Poly, s : PolyVec, mp : Poly;
    c1, c2 <- $cph;
    u <- decodeU $c1;
    v <- decodeV $c2;
    s <- decode12Vec $sk;
    mp <- polyAdd $v (polyNeg (invntt (nttDotp $s (nttv $u))));
    return encode1 $mp
  };
}

end MLKEM.Models.Gaudi
