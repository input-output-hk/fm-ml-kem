import MLKEM.Models.Gaudi.KPKE

/-! MLKEM.ec. The internal procedures take explicit coins. The two
checked procedures retain the success flag and zero outputs on key failure. -/

namespace MLKEM.Models.Gaudi
open GaudisCrypt

variable [Params] [Keccak]

module MLKEM {
  proc keygen_internal (coins : Seed × Seed) : (PublicKey × SecretKey) {
    var d : Seed, z : Seed, pk : PublicKey, sk : PKVec, hpk : Seed;
    d, z <- $coins;
    pk, sk <- call KPKE.keygen ($d);
    hpk <- hPk $pk;
    return ($pk, ($sk, $pk, $hpk, $z))
  };

  proc encaps_internal (pk : PublicKey, coins : Seed) : (Ciphertext × Seed) {
    var hpk : Seed, key : Seed, r : Seed, c : Ciphertext;
    hpk <- hPk $pk;
    key, r <- gMhpk $coins $hpk;
    c <- call KPKE.encrypt ($pk, $coins, $r);
    return ($c, $key)
  };

  proc decaps_internal (cph : Ciphertext, sk : SecretKey) : Seed {
    var skp : PKVec, pk : PublicKey, hpk : Seed, z : Seed, m : Seed,
      key : Seed, r : Seed, fallback : Seed, c : Ciphertext;
    skp, pk, hpk, z <- $sk;
    m <- call KPKE.decrypt ($skp, $cph);
    key, r <- gMhpk $m $hpk;
    fallback <- rejectKey $z $cph;
    c <- call KPKE.encrypt ($pk, $m, $r);
    if ($c != $cph) {
      key <- $fallback;
    }
    return $key
  };

  proc encaps_derand (pk : PublicKey, coins : Seed) : (Bool × Ciphertext × Seed) {
    var b : Bool, c : Ciphertext, key : Seed;
    b <- checkEk $pk;
    c, key <- (ctZero, ssZero);
    if ($b) {
      c, key <- call MLKEM.encaps_internal ($pk, $coins);
    }
    return ($b, $c, $key)
  };

  proc decaps (cph : Ciphertext, sk : SecretKey) : (Bool × Seed) {
    var b : Bool, key : Seed;
    b <- checkDk $sk;
    key <- ssZero;
    if ($b) {
      key <- call MLKEM.decaps_internal ($cph, $sk);
    }
    return ($b, $key)
  };
}

end MLKEM.Models.Gaudi
