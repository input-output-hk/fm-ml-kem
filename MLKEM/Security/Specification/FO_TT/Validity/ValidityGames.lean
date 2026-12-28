import MLKEM.Security.Specification.FO_TT.FO_TT

/-! FO_TT.ec, lines 805–980 and 1011–1048. Counted interfaces, reductions for recovering
a message or a list of candidates, and the first validity game. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables


-- Project get directly when TT is applied inside a parameterized module.
module_subtype (@PROM.FullRO.RO_T plaintext randomness) <: (POracle (in_t := plaintext) (out_t := randomness))

module_var CountO.c_cvo : ℤ
module_var CountO.c_pco : ℤ
module_var CountO.c_h : ℤ

-- init has no dependence on O and is private to the game.
module CountInit {
  proc init () : Unit {
    CountO.c_h <- 0;
    CountO.c_cvo <- 0;
    CountO.c_pco <- 0;
    return ()
  };
}

module CountO using (O : PKEROM.VA_ORC) : PKEROM.VA_ORC {
  proc cvo (c : ciphertext) : Bool {
    var r : Bool;
    r <- call O.cvo ($c);
    CountO.c_cvo <- $CountO.c_cvo + 1;
    return $r
  };
  proc pco (m : plaintext, c : ciphertext) : Bool {
    var r : Bool;
    r <- call O.pco ($m, $c);
    CountO.c_pco <- $CountO.c_pco + 1;
    return $r
  };
}

module CountH using (H : Hash) : Hash {
  proc get (x : plaintext) : randomness {
    var r : randomness;
    r <- call H.get ($x);
    CountO.c_h <- $CountO.c_h + 1;
    return $r
  };
}

set_option hygiene false in
scoped macro "PCVACount(" adv:ident ", " extra:ident ")" : term =>
  `(∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-$adv,-$extra}),
    ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-$adv,-$extra}),
    hoare[ $adv:ident(CountH(O),CountO(V)).find :
      §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
      §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ])

set_option hygiene false in
scoped macro "PCVALossless(" adv:ident ", " extra:ident ")" : term =>
  `(∀ (O <: Hash {-$adv,-$extra}), ∀ (V <: PKEROM.VA_ORC {-$adv,-$extra}), islossless V.cvo →
    islossless V.pco → islossless O.get → islossless $adv:ident(O,V).find)

module_var Gm.m : plaintext
module_var Gm.r : randomness
module_var Gm.log : FMap plaintext randomness
module_var Gm.bad_corr : Option plaintext
module_var O_AdvOW.pk : pkey

module O_AdvOW : PKEROM.VA_ORC {
  proc cvo (c : ciphertext) : Bool {
    var rv : Bool;
    rv <- false;
    if ($c ≠ $PKEROM.OW_PCVA.cc) {
      rv <- decide (FO_TT.find (fun m r => decide ($c = enc r $O_AdvOW.pk m)) $RO.RO.m ≠ none);
    }
    return $rv
  };
  proc pco (m : plaintext, c : ciphertext) : Bool {
    var r : randomness, c' : ciphertext;
    r <- call RO.RO.get ($m);
    c' <- enc $r $O_AdvOW.pk $m;
    return decide ($c = $c')
  };
}

-- Name the two closed oracle arguments for Gaudi's module elaborator.
noncomputable def AdvH : Hash := CountH(RO.RO.asRO)
noncomputable def AdvV : PKEROM.VA_ORC := CountO(O_AdvOW)

module AdvOW using (A : PKEROM.PCVA_ADV) : Base.OW_CPA_ADV {
  proc find (pk0 : pkey, c : ciphertext) : (Option plaintext) {
    var m' : Option plaintext;
    O_AdvOW.pk <- $pk0;
    _ <- call RO.RO.init ();
    PKEROM.OW_PCVA.cc <- $c;
    _ <- call CountInit.init ();
    m' <- call A(AdvH,AdvV).find ($O_AdvOW.pk, $PKEROM.OW_PCVA.cc);
    return $m'
  };
}

module AdvOW_query using (A : PKEROM.PCVA_ADV) : Base.OW_CPA_ADV {
  proc main (pk0 : pkey, c : ciphertext) : Unit {
    var m' : Option plaintext;
    O_AdvOW.pk <- $pk0;
    _ <- call RO.RO.init ();
    PKEROM.OW_PCVA.cc <- $c;
    _ <- call CountInit.init ();
    m' <- call A(AdvH,AdvV).find ($O_AdvOW.pk, $PKEROM.OW_PCVA.cc);
    return ()
  };
  proc find (pk0 : pkey, c : ciphertext) : (Option plaintext) {
    var i : ℤ;
    _ <- call AdvOW_query(A).main ($pk0, $c);
    i <$ dinter 0 (qH + qP - 1);
    return some (nth default (FSet.elems (FMap.fdom $RO.RO.m)) $i)
  };
}

module AdvOWL_query using (A : PKEROM.PCVA_ADV) : Base.OWL_CPA_ADV {
  proc find (pk0 : pkey, c : ciphertext) : (List plaintext) {
    _ <- call AdvOW_query(A).find ($pk0, $c);
    return FSet.elems (FMap.fdom $RO.RO.m)
  };
}

moduletype PCOT {
  proc pco (m : plaintext, c : ciphertext) -> Bool;
}

module PCO using (O : RO.RO_T) : PCOT {
  proc pco (m : plaintext, c : ciphertext) : Bool {
    var m' : Option plaintext, rv : Bool, r : randomness, c' : ciphertext;
    rv <- false;
    m' <- dec ($PKEROM.OW_PCVA.sk).2 $c;
    if ($m' ≠ none) {
      if ($m' = some $m) {
        r <- call O.get ($m);
        c' <- enc $r ($PKEROM.OW_PCVA.sk).1 $m;
        rv <- decide ($c = $c');
      } else {
        _ <- call O.sample ($m);
        r <- call O.get (@oget plaintext _ $m');
      }
    } else {
      _ <- call O.sample ($m);
    }
    return $rv
  };
}

module G.O using (P : PCOT, O : RO.RO_T) : PKEROM.VA_ORC {
  proc cvo (c : ciphertext) : Bool {
    var m : Option plaintext;
    m <- none;
    if ($c ≠ $PKEROM.OW_PCVA.cc) {
      m <- call TT(O).dec ($PKEROM.OW_PCVA.sk, $c);
    }
    return decide ($m ≠ none)
  };
  proc pco = P.pco;
}

module PCO1 using (O : RO.RO_T) : PCOT {
  proc pco (m : plaintext, c : ciphertext) : Bool {
    var m' : Option plaintext, rv : Bool, r : randomness, c' : ciphertext;
    rv <- false;
    m' <- dec ($PKEROM.OW_PCVA.sk).2 $c;
    if ($m' ≠ none) {
      if ($m' = some $m) {
        r <- call O.get ($m);
        c' <- enc $r ($PKEROM.OW_PCVA.sk).1 $m;
        rv <- decide ($c = $c');
      } else {
        r <- call O.get ($m);
        _ <- call O.sample (@oget plaintext _ $m');
      }
    } else {
      r <- call O.get ($m);
    }
    return $rv
  };
}

module PCO2 using (O : RO.RO_T) : PCOT {
  proc pco (m : plaintext, c : ciphertext) : Bool {
    var m' : Option plaintext, rv : Bool, r : randomness, c' : ciphertext;
    rv <- false;
    m' <- dec ($PKEROM.OW_PCVA.sk).2 $c;
    r <- call O.get ($m);
    if ($m' = some $m) {
      c' <- enc $r ($PKEROM.OW_PCVA.sk).1 $m;
      rv <- decide ($c = $c');
    }
    return $rv
  };
}

module G using (A : PKEROM.PCVA_ADV, P : PCOT, O : RO.RO_T) {
  proc distinguish () : Bool {
    var pk : pkey, r : randomness, m : plaintext, m' : Option plaintext, b : Bool;
    _ <- call O.init ();
    pk, PKEROM.OW_PCVA.sk.intoGlobal <- call TT(O).kg ();
    m <$ dplaintext;
    r <- call O.get ($m);
    PKEROM.OW_PCVA.cc <- enc $r $pk $m;
    m' <- call A(O,G.O(P,O)).find ($pk, $PKEROM.OW_PCVA.cc);
    b <- decide ($m' ≠ none ∧ dec ($PKEROM.OW_PCVA.sk).2 $PKEROM.OW_PCVA.cc = $m');
    return $b
  };
}

end MLKEM.Security.Specification.FO_TT
