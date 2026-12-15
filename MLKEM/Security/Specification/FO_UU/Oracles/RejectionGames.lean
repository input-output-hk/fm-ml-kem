import MLKEM.Security.Specification.Games.PRF
import MLKEM.Security.Specification.FO_UU.FO_UU

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))


-- EC: clone import PRF as J ... clone import RF ... clone import PseudoRF.
clone MLKEM.Security.Specification.PRFGames as J with
  type D <- ciphertext, type R <- key, type K <- K,
  op dR <- fun _ => dkey, op dK <- dK, op F <- F
  proof * by first | exact dK_ll | (intro _; exact dkey_ll)

module_var CountHx2.c_ht : ℤ
module_var CountHx2.c_hu : ℤ

module CountInit {
  proc init () : Unit {
    CountHx2.c_ht <- 0;
    CountHx2.c_hu <- 0;
    return ()
  };
}

module CountHx2 using (H : KEMROMx2.POracle_x2) : KEMROMx2.POracle_x2 {
  proc get1 (x : plaintext) : randomness {
    var r : randomness;
    r <- call H.get1 ($x);
    CountHx2.c_ht <- $CountHx2.c_ht + 1;
    return $r
  };
  proc get2 (x : plaintext) : key {
    var r : key;
    r <- call H.get2 ($x);
    CountHx2.c_hu <- $CountHx2.c_hu + 1;
    return $r
  };
}

module UU1 using (PRFO : J.PRF_Oracles, H : KEMROMx2.POracle_x2) : (KEM.Scheme (pkey := pkey)
    (skey := (pkey × skey) × K) (ciphertext := ciphertext) (key := key)) {
  proc kg () : (pkey × ((pkey × skey) × K)) {
    var kp : pkey × skey;
    kp <$ kg;
    return (($kp).1, ($kp, default))
  };
  proc enc = UU(H).enc;
  proc dec (sk : (pkey × skey) × K, c : ciphertext) : (Option key) {
    var m' : Option plaintext, k : key;
    k <- default;
    m' <- call T.TT(HT(H)).dec (($sk).1, $c);
    if ($m' = none) {
      k <- call PRFO.f ($c);
    } else {
      k <- call H.get2 (@oget plaintext _ $m');
    }
    return some $k
  };
}

-- KEM_ROM_x2.CCA.O with UU1's first argument fixed by the caller.
-- Gaudi accepts one tuple of module arguments, so expand the partial application.
module Gm1P.O using (H : KEMROMx2.Oracle_x2, PRFO : J.PRF_Oracles) :
    (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {
  proc dec (c : ciphertext) : (Option key) {
    var k : Option key;
    k <- none;
    if (some $c ≠ $KEMROMx2.CCA.cstar) {
      k <- call UU1(PRFO,H).dec ($KEMROMx2.CCA.sk, $c);
    }
    return $k
  };
}

module Gm1P using (H : KEMROMx2.Oracle_x2, A : KEMROMx2.CCA_ADV, PRFO : J.PRF_Oracles) {
  proc main' () : Bool {
    var pk : pkey, k1 : key, ck0 : ciphertext × key, b : Bool, b' : Bool;
    _ <- call H.init ();
    KEMROMx2.CCA.cstar <- none;
    pk, KEMROMx2.CCA.sk.intoGlobal <- call UU1(PRFO,H).kg ();
    k1 <$ dkey;
    b <$ dbool;
    ck0 <- call UU1(PRFO,H).enc ($pk);
    KEMROMx2.CCA.cstar <- some ($ck0).1;
    b' <- call A(H,Gm1P.O(H,PRFO)).guess ($pk, ($ck0).1, if $b then $k1 else ($ck0).2);
    return decide ($b' = $b)
  };
}

module Gm1 using (H : KEMROMx2.Oracle_x2, A : KEMROMx2.CCA_ADV) {
  proc main () : Bool {
    var b : Bool;
    _ <- call J.RF.init ();
    b <- call Gm1P(H,A,J.RF).main' ();
    return $b
  };
}

-- Give the closed pair of oracles a name in the distinguisher.
module RealRO : KEMROMx2.Oracle_x2 {
  proc init = KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO).init;
  proc get1 = KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO).get1;
  proc get2 = KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO).get2;
}

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m}

module D using (PRFO : J.PRF_Oracles) : J.Test {
  proc distinguish = Gm1P(RealRO,A,PRFO).main';
}

end
end MLKEM.Security.Specification.FO_UU
