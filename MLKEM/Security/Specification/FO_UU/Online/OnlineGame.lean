import MLKEM.Security.Specification.FO_UU.Inversion.InversionGame
import MLKEM.Security.Specification.FO_UU.IndependentKey.IndependentGame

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


/-! FO_UU.ec 570–637. Record the match count and latest match at the
first query of each message, using only the public hash interface. -/

module_var H2BOWMod.crd : ℤ
module_var H2BOWMod.mf : Option plaintext

module H2BOWMod using (O1 : T.Hash) : KEMROMx2.Oracle_x2 {
  proc init () : Unit { return () };
  proc get1 = O1.get;
  proc get2 (m : plaintext) : key {
    var k : key, cm : ciphertext, r : randomness;
    r <- call O1.get ($m);
    cm <- enc $r ($KEMROMx2.CCA.sk).1.1 $m;
    H1.bad <- if dec ($KEMROMx2.CCA.sk).1.2 $cm ≠ some $m then true else $H1.bad;
    H2.merr <- if $H2.merr = none ∧ $H1.bad then some $m else $H2.merr;
    H2.invert <- if $KEMROMx2.CCA.cstar ≠ none ∧ $m = $H2.mtgt ∧
        dec ($KEMROMx2.CCA.sk).1.2 (oget $KEMROMx2.CCA.cstar) = some $H2.mtgt
      then true else $H2.invert;
    k <$ dkey;
    if (¬ FMap.dom $RO2.RO.m $m) {
      H2BOWMod.crd <- $H2BOWMod.crd + (if some $cm = $KEMROMx2.CCA.cstar then 1 else 0);
      H2BOWMod.mf <- if some $cm = $KEMROMx2.CCA.cstar then some $m else $H2BOWMod.mf;
      if (assoc $UU2.lD $cm ≠ none) {
        k <- oget (assoc $UU2.lD $cm);
      } else {
        UU2.lD <- ($cm,$k) :: $UU2.lD;
      }
      RO2.RO.m <- FMap.set $RO2.RO.m $m $k;
    }
    return oget (FMap.get $RO2.RO.m $m)
  };
}

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf}


module BUUOWMod using (H : T.Hash, O : T.PKEROM.VA_ORC) :
    (PKE.OW_CPA_ADV (pkey := pkey) (plaintext := plaintext) (ciphertext := ciphertext)) {
  proc find (pk : pkey, cm : ciphertext) : (Option plaintext) {
    var k1 : key, k2 : key, b : Bool, b' : Bool;
    H1.bad <- false;
    H2.merr <- none;
    H2.invert <- false;
    _ <- call J.RF.init ();
    _ <- call RO2.RO.init ();
    UU2.lD <- [];
    KEMROMx2.CCA.cstar <- none;
    KEMROMx2.CCA.sk <- (($pk, default), default);
    k1 <$ dkey;
    k2 <$ dkey;
    b <$ dbool;
    UU2.lD <- ($cm,default) :: $UU2.lD;
    KEMROMx2.CCA.cstar <- some $cm;
    H2BOWMod.crd <- 0;
    H2BOWMod.mf <- none;
    _ <- call CountInit.init ();
    b' <- call A(Counted(H2BOWMod(H)), KEMROMx2.CCA.O(Counted(H2BOWMod(H)),UU2)).guess
      ($pk, $cm, if $b then $k1 else $k2);
    return if $H2BOWMod.crd = 1 then $H2BOWMod.mf else none
  };
}

end
end MLKEM.Security.Specification.FO_UU
