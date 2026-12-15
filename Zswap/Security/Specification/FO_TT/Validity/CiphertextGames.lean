import Zswap.Security.Specification.FO_TT.Validity.Validity
import Zswap.Security.Specification.Probability.HybridBound

/-! FO_TT.ec, lines 1087–1207. Ciphertext validity uses the log of
adversary queries, the challenge's stored randomness, or the selected
hybrid oracle. The hybrid input packs the three EC arguments into a
tuple, including the paired TT secret key. -/

set_option ec.strict true
namespace Zswap.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))


clone Zswap.Security.Specification.Hybrid as Hybrid0 with
  type input <- plaintext × (pkey × skey) × ciphertext,
  type output <- Bool, type inleaks <- Option plaintext,
  type outleaks <- Option randomness, type outputA <- Bool,
  op q <- qV
  proof * by exact ge0_qV

module Orclb_ using (O : RO.RO_T) : Hybrid0.Orclb {
  proc leaks (il : Option plaintext) : (Option randomness) {
    var re : Option randomness, r : randomness;
    if ($il = none) {
      _ <- call O.init ();
      re <- none;
    } else {
      r <- call O.get (@oget plaintext _ $il);
      re <- some $r;
    }
    return $re
  };
  proc orclL (x : plaintext × (pkey × skey) × ciphertext) : Bool {
    var r : randomness, c' : ciphertext, rv : Bool;
    r <- call O.get (($x).1);
    c' <- enc $r ($x).2.1.1 ($x).1;
    rv <- decide (($x).2.2 = $c');
    return $rv
  };
  proc orclR (_x : plaintext × (pkey × skey) × ciphertext) : Bool {
    return false
  };
}

noncomputable abbrev Orclb : Hybrid0.Orclb := Orclb_(RO.RO.asRO)

module H using (O : Hash) : Hash {
  proc get (x : plaintext) : randomness {
    var r : randomness;
    if (¬ FMap.dom $Gm.log $x) {
      r <- call O.get ($x);
      Gm.log <- FMap.set $Gm.log $x $r;
    }
    return oget (FMap.get $Gm.log $x)
  };
}

module G0.RO using (Ob : Hybrid0.Orclb) : PKEROM.Oracle {
  proc init () : Unit {
    _ <- call Ob.leaks (none);
    Gm.log <- FMap.empty;
    return ()
  };
  proc get (m : plaintext) : randomness {
    var r : Option randomness;
    r <- call Ob.leaks (some $m);
    return oget $r
  };
}

module G0.O using (Ob : Hybrid0.Orclb, Oh : Hybrid0.Orcl) : PKEROM.VA_ORC {
  proc cvo (c : ciphertext) : Bool {
    var rv : Bool, m' : Option plaintext, r : randomness, c' : ciphertext;
    rv <- false;
    if ($c ≠ $PKEROM.OW_PCVA.cc) {
      m' <- dec ($PKEROM.OW_PCVA.sk).2 $c;
      if ($m' ≠ none) {
        if (FMap.dom $Gm.log (@oget plaintext _ $m')) {
          r <- oget (FMap.get $Gm.log (@oget plaintext _ $m'));
          c' <- enc $r ($PKEROM.OW_PCVA.sk).1 (@oget plaintext _ $m');
          rv <- decide ($c = $c');
        } else {
          if (@oget plaintext _ $m' = $Gm.m) {
            c' <- enc $Gm.r ($PKEROM.OW_PCVA.sk).1 (@oget plaintext _ $m');
            rv <- decide ($c = $c');
          } else {
            rv <- call Oh.orcl ((@oget plaintext _ $m', $PKEROM.OW_PCVA.sk, $c));
          }
        }
      }
    }
    return $rv
  };
  proc pco (m : plaintext, c : ciphertext) : Bool {
    var m' : Option plaintext, rv : Bool, r : randomness, c' : ciphertext;
    rv <- false;
    m' <- dec ($PKEROM.OW_PCVA.sk).2 $c;
    r <- call H(G0.RO(Ob)).get ($m);
    if ($m' = some $m) {
      c' <- enc $r ($PKEROM.OW_PCVA.sk).1 $m;
      rv <- decide ($c = $c');
    }
    return $rv
  };
}

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0}

module G0 using (Ob : Hybrid0.Orclb, Oh : Hybrid0.Orcl) : Hybrid0.Adv {
  proc main () : Bool {
    var pk : pkey, m' : Option plaintext, b : Bool;
    _ <- call G0.RO(Ob).init ();
    pk, PKEROM.OW_PCVA.sk.intoGlobal <- call TT(G0.RO(Ob)).kg ();
    Gm.m <$ dplaintext;
    Gm.r <- call G0.RO(Ob).get ($Gm.m);
    PKEROM.OW_PCVA.cc <- enc $Gm.r $pk $Gm.m;
    _ <- call CountInit.init ();
    m' <- call A(CountH(H(G0.RO(Ob))),CountO(G0.O(Ob,Oh))).find ($pk,$PKEROM.OW_PCVA.cc);
    b <- decide ($m' ≠ none ∧ dec ($PKEROM.OW_PCVA.sk).2 $PKEROM.OW_PCVA.cc = $m');
    return $b
  };
}

noncomputable example : Hybrid0.AdvOrclb := G0
end
end Zswap.Security.Specification.FO_TT
