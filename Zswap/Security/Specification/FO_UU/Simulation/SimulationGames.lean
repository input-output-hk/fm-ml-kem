import Zswap.Security.Specification.FO_UU.Simulation.KeyCache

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


/-! FO_UU.ec 260–388. Replace decapsulation by a consistent table
of keys, and remember the first message that fails decryption. -/

module_var UU2.lD : List (ciphertext × key)
module_var H1.bad : Bool
module_var H2.merr : Option plaintext
module_var H2.invert : Bool
module_var H2.mtgt : plaintext

module UU1RF using (H : KEMROMx2.POracle_x2) : (KEM.Scheme (pkey := pkey)
    (skey := (pkey × skey) × K) (ciphertext := ciphertext) (key := key)) {
  proc kg = UU1(J.RF,H).kg;
  proc enc = UU1(J.RF,H).enc;
  proc dec = UU1(J.RF,H).dec;
}

module UU2 using (H : KEMROMx2.POracle_x2) : (KEM.Scheme (pkey := pkey)
    (skey := (pkey × skey) × K) (ciphertext := ciphertext) (key := key)) {
  proc kg = UU1(J.RF,H).kg;
  proc enc = UU1(J.RF,H).enc;
  proc dec (_sk : (pkey × skey) × K, c : ciphertext) : (Option key) {
    var k : key, ko : Option key;
    ko <- none;
    if (assoc $UU2.lD $c ≠ none) {
      ko <- assoc $UU2.lD $c;
    } else {
      k <$ dkey;
      ko <- some $k;
      UU2.lD <- ($c,$k) :: $UU2.lD;
    }
    return $ko
  };
}

module H1 : KEMROMx2.Oracle_x2 {
  proc init () : Unit { return () };
  proc get1 = RO_x2E.get1;
  proc get2 (m : plaintext) : key {
    var k : key, cm : ciphertext;
    cm <- enc ($FunRO.f $m) ($KEMROMx2.CCA.sk).1.1 $m;
    H1.bad <- if dec ($KEMROMx2.CCA.sk).1.2 $cm ≠ some $m then true else $H1.bad;
    k <$ dkey;
    if (¬ FMap.dom $RO2.RO.m $m) {
      RO2.RO.m <- FMap.set $RO2.RO.m $m $k;
    }
    return oget (FMap.get $RO2.RO.m $m)
  };
}

module H2 using (O1 : T.Hash) : KEMROMx2.Oracle_x2 {
  proc init () : Unit { return () };
  proc get1 = RO_x2E.get1;
  proc get2 (m : plaintext) : key {
    var k : key, cm : ciphertext, r : randomness;
    H2.mtgt <- if $KEMROMx2.CCA.cstar = none then $m else $H2.mtgt;
    r <- call O1.get ($m);
    cm <- enc $r ($KEMROMx2.CCA.sk).1.1 $m;
    H1.bad <- if dec ($KEMROMx2.CCA.sk).1.2 $cm ≠ some $m then true else $H1.bad;
    H2.merr <- if $H2.merr = none ∧ $H1.bad then some $m else $H2.merr;
    H2.invert <- if $KEMROMx2.CCA.cstar ≠ none ∧ $m = $H2.mtgt ∧
        dec ($KEMROMx2.CCA.sk).1.2 (oget $KEMROMx2.CCA.cstar) = some $H2.mtgt
      then true else $H2.invert;
    k <$ dkey;
    if (¬ FMap.dom $RO2.RO.m $m) {
      if (assoc $UU2.lD $cm ≠ none) {
        k <- oget (assoc $UU2.lD $cm);
      } else {
        UU2.lD <- if $H1.bad then $UU2.lD else ($cm,$k) :: $UU2.lD;
      }
      RO2.RO.m <- if $H1.bad then $RO2.RO.m else FMap.set $RO2.RO.m $m $k;
    }
    return if $H1.bad then default else oget (FMap.get $RO2.RO.m $m)
  };
}

module Gm2 using (H : KEMROMx2.Oracle_x2, S : KEMROMx2.Scheme, A : KEMROMx2.CCA_ADV) {
  proc main2 () : Bool {
    var pk : pkey, k1 : key, ck0 : ciphertext × key, b : Bool, b' : Bool;
    H1.bad <- false;
    H2.merr <- none;
    H2.invert <- false;
    _ <- call J.RF.init ();
    _ <- call RO_x2E.init ();
    UU2.lD <- [];
    KEMROMx2.CCA.cstar <- none;
    pk, KEMROMx2.CCA.sk.intoGlobal <- call S(H).kg ();
    k1 <$ dkey;
    b <$ dbool;
    ck0 <- call UU2(H).enc ($pk);
    KEMROMx2.CCA.cstar <- some ($ck0).1;
    b' <- call A(H,KEMROMx2.CCA.O(H,S)).guess ($pk, ($ck0).1, if $b then $k1 else ($ck0).2);
    return decide ($b' = $b)
  };
  proc main () : Bool {
    var win : Bool, nobias : Bool;
    win <- call Gm2(H,S,A).main2 ();
    nobias <$ dbool;
    return if $H1.bad then $nobias else $win
  };
}

end Zswap.Security.Specification.FO_UU
