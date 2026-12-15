import MLKEM.Security.Specification.FO_UU.Simulation.SimulationState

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


/-! FO_UU.ec 428–504. Sample an independent challenge key and
leave the challenge message out of the second oracle's table. -/

module Gm3 using (H : KEMROMx2.Oracle_x2, S : KEMROMx2.Scheme, A : KEMROMx2.CCA_ADV) {
  proc main () : Bool {
    var pk : pkey, k1 : key, k2 : key, b : Bool, b' : Bool, r : randomness, cm : ciphertext, nobias : Bool;
    H1.bad <- false;
    H2.merr <- none;
    H2.invert <- false;
    _ <- call J.RF.init ();
    _ <- call RO_x2E.init ();
    UU2.lD <- [];
    KEMROMx2.CCA.cstar <- none;
    pk, KEMROMx2.CCA.sk.intoGlobal <- call S(H).kg ();
    k1 <$ dkey;
    k2 <$ dkey;
    b <$ dbool;
    H2.mtgt <$ dplaintext;
    r <- call H.get1 ($H2.mtgt);
    cm <- enc $r $pk $H2.mtgt;
    H1.bad <- if dec ($KEMROMx2.CCA.sk).1.2 $cm ≠ some $H2.mtgt then true else $H1.bad;
    H2.merr <- if $H2.merr = none ∧ $H1.bad then some $H2.mtgt else $H2.merr;
    UU2.lD <- ($cm,default) :: $UU2.lD;
    KEMROMx2.CCA.cstar <- some $cm;
    b' <- call A(H,KEMROMx2.CCA.O(H,S)).guess ($pk, $cm, if $b then $k1 else $k2);
    nobias <$ dbool;
    return if $H1.bad then $nobias else decide ($b' = $b)
  };
  proc main_0adv () : Bool {
    var pk : pkey, k : key, b : Bool, b' : Bool, r : randomness, cm : ciphertext, nobias : Bool;
    H1.bad <- false;
    H2.merr <- none;
    H2.invert <- false;
    _ <- call J.RF.init ();
    _ <- call RO_x2E.init ();
    UU2.lD <- [];
    KEMROMx2.CCA.cstar <- none;
    pk, KEMROMx2.CCA.sk.intoGlobal <- call S(H).kg ();
    k <$ dkey;
    H2.mtgt <$ dplaintext;
    r <- call H.get1 ($H2.mtgt);
    cm <- enc $r $pk $H2.mtgt;
    H1.bad <- if dec ($KEMROMx2.CCA.sk).1.2 $cm ≠ some $H2.mtgt then true else $H1.bad;
    H2.merr <- if $H2.merr = none ∧ $H1.bad then some $H2.mtgt else $H2.merr;
    UU2.lD <- ($cm,default) :: $UU2.lD;
    KEMROMx2.CCA.cstar <- some $cm;
    b' <- call A(H,KEMROMx2.CCA.O(H,S)).guess ($pk, $cm, $k);
    nobias <$ dbool;
    b <$ dbool;
    return if $H1.bad then $nobias else decide ($b' = $b)
  };
}

end MLKEM.Security.Specification.FO_UU
