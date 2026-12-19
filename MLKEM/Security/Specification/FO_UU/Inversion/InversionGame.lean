import MLKEM.Security.Specification.FO_UU.Simulation.FailureGame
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


/-! FO_UU.ec 506–570. The reduction can answer queries using the public
key alone. It returns a message only when a single query matches. -/

noncomputable def candidates (pk : pkey) (c : ciphertext) (f : plaintext → randomness)
    (ro : FMap plaintext key) : Finset plaintext :=
  (FMap.fdom ro).filter fun m => enc (f m) pk m = c

noncomputable def uniqueQuery (pk : pkey) (c : ciphertext) (f : plaintext → randomness)
    (ro : FMap plaintext key) : Option plaintext :=
  let ms := candidates pk c f ro
  if ms.card = 1 then some (ms.toList.headD default) else none

module H2BOW using (O1 : T.Hash) : KEMROMx2.Oracle_x2 {
  proc init () : Unit { return () };
  proc get1 = RO_x2E.get1;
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

module BOWHash using (H : T.Hash) : KEMROMx2.Oracle_x2 {
  proc init () : Unit { return () };
  proc get1 = H.get;
  proc get2 = H2BOW(H).get2;
}

-- The second oracle touches the challenge, the error log and both tables.
@[fp_bound] theorem fvP_H2BOW : FVP.fvP H2BOW ≤
    (FunRO.f.footprint ⊔ (KEMROMx2.CCA.sk.footprint ⊔ (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔ (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ RO2.RO.m.footprint)))))))) := by
  fp_module_using [fvP_RO_x2E_get1] (Lens.pair FunRO.f (Lens.pair KEMROMx2.CCA.sk (Lens.pair KEMROMx2.CCA.cstar (Lens.pair H1.bad (Lens.pair H2.mtgt (Lens.pair H2.invert (Lens.pair H2.merr (Lens.pair UU2.lD RO2.RO.m))))))))

-- BOWHash delegates both queries to H2BOW.
set_option maxHeartbeats 600000 in
@[fp_bound] theorem fvP_BOWHash : FVP.fvP BOWHash ≤
    (FunRO.f.footprint ⊔ (KEMROMx2.CCA.sk.footprint ⊔ (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔ (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ RO2.RO.m.footprint)))))))) := by
  fp_module_using [fvP_H2BOW] (Lens.pair FunRO.f (Lens.pair KEMROMx2.CCA.sk (Lens.pair KEMROMx2.CCA.cstar (Lens.pair H1.bad (Lens.pair H2.mtgt (Lens.pair H2.invert (Lens.pair H2.merr (Lens.pair UU2.lD RO2.RO.m))))))))

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc}


module BUUOW using (H : T.Hash, O : T.PKEROM.VA_ORC) :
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
    b' <- call A(BOWHash(H), KEMROMx2.CCA.O(BOWHash(H),UU2)).guess
      ($pk, $cm, if $b then $k1 else $k2);
    return uniqueQuery $pk (oget $KEMROMx2.CCA.cstar) $FunRO.f $RO2.RO.m
  };
}

end
end MLKEM.Security.Specification.FO_UU
