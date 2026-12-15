import Zswap.Security.Specification.FO_MLKEM.PairedCorrectness
import Zswap.Security.Specification.Gaudi.HoareAnd
import Zswap.Security.Specification.FO_UU.Oracles.RejectionGames

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

/-! FO_MLKEM.ec, B1x2. The reduction reads the challenge public key
only through pkh. Cache that hash at the start of guess. An off-target
query uses the private table and a target query uses the two oracles. -/

module_var B1x2.hash : pkhash

module CountK using (H : KHash) : KHash {
  proc get = CountH(H).get;
}

module BH using (H : KEMROMx2.POracle_x2) : KHash {
  proc get (x : plaintext × pkhash) : (key × randomness) {
    var k : key, r : randomness;
    k, r <- call RO.RO.get ($x);
    if (($x).2 = $B1x2.hash) {
      r <- call H.get1 (($x).1);
      k <- call H.get2 (($x).1);
    }
    return ($k, $r)
  };
}

section
declare module A <: KEMROM.CCA_ADV {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu}

module B1x2 using (H : KEMROMx2.POracle_x2,
    O : (KEM.CCA_ORC (ciphertext := ciphertext) (key := key))) :
    (KEM.Adversary (pkey := pkey) (key := key) (ciphertext := ciphertext)) {
  proc guess (pk : pkey, c : ciphertext, k : key) : Bool {
    var b : Bool;
    B1x2.hash <- pkh $pk;
    CountH.c_h <- 0;
    _ <- call RO.RO.init ();
    b <- call A(CountK(BH(H)),O).guess ($pk, $c, $k);
    return $b
  };
}

end
end Zswap.Security.Specification.FO_UU
