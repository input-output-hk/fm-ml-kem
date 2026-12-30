import MLKEM.Security.Specification.FO_TT.QueryLog
import GaudisCrypt.Logic.PHoareRnd
import GaudisCrypt.Logic.ECModuleTactics
import GaudisCrypt.Logic.ECModuleAgreement
import MLKEM.Security.Specification.Games.OneWay
import MLKEM.Security.Specification.Games.PKEOracle
import GaudisCrypt.Lib.EC.DInterval

/-! FO_TT.ec, lines 70–257 and CO1_lossless. Base encryption, its
re-encryption transform and the correctness reduction's query wrapper. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]

theory_params where
  dplaintext : SubProbability plaintext
  dplaintext_fu : is_full dplaintext
  dplaintext_ll : is_lossless dplaintext
  dplaintext_uni : is_uniform dplaintext
  randd : SubProbability randomness
  randd_ll : is_lossless randd
  kg : SubProbability (pkey × skey)
  kg_ll : is_lossless kg
  enc : randomness → pkey → plaintext → ciphertext
  dec : skey → ciphertext → Option plaintext
  qH : ℤ
  ge0_qH : 0 ≤ qH
  qV : ℤ
  ge0_qV : 0 ≤ qV
  qP : ℤ
  ge0_qP : 0 ≤ qP
  qHC : ℤ
  ge0_qHC : 0 ≤ qHC

clone MLKEM.Security.Specification.PKE as Base with
  type plaintext <- plaintext, type pkey <- pkey, type skey <- skey,
  type ciphertext <- ciphertext, op dplaintext <- dplaintext
  proof * by first | exact dplaintext_ll | exact dplaintext_uni | exact dplaintext_fu

module BasePKE : Base.Scheme {
  proc kg () : (pkey × skey) {
    var kpair : pkey × skey;
    kpair <$ kg;
    return $kpair
  };
  proc enc (pk : pkey, m : plaintext) : ciphertext {
    var r : randomness, c : ciphertext;
    r <$ randd;
    c <- enc $r $pk $m;
    return $c
  };
  proc dec (sk : skey, c : ciphertext) : (Option plaintext) {
    return dec $sk $c
  };
}

clone MLKEM.Security.Specification.PKE_ROM as PKEROM with
  type pkey <- pkey, type skey <- pkey × skey, type plaintext <- plaintext,
  type ciphertext <- ciphertext, type in_t <- plaintext, type out_t <- randomness,
  op dplaintext <- dplaintext
  proof * by exact dplaintext_ll

clone GaudisCrypt.EC.PROM.FullRO as RO with
  type in_t <- plaintext, type out_t <- randomness,
  op dout <- fun _ => randd, type d_in_t <- Unit, type d_out_t <- Bool

abbrev Hash := @POracle plaintext randomness

module TT using (H : Hash) : (PKE.Scheme (pkey := pkey) (skey := pkey × skey)
    (plaintext := plaintext) (ciphertext := ciphertext)) {
  proc kg () : (pkey × (pkey × skey)) {
    var kpair : pkey × skey;
    kpair <$ kg;
    return (($kpair).1, $kpair)
  };
  proc enc (pk : pkey, m : plaintext) : ciphertext {
    var r : randomness, c : ciphertext;
    r <- call H.get ($m);
    c <- enc $r $pk $m;
    return $c
  };
  proc dec (sk : pkey × skey, c : ciphertext) : (Option plaintext) {
    var m' : Option plaintext, r : randomness, c' : ciphertext, rv : Option plaintext;
    rv <- none;
    m' <- dec ($sk).2 $c;
    if ($m' ≠ none) {
      r <- call H.get (@oget plaintext _ $m');
      c' <- FO_TT.enc $r ($sk).1 (@oget plaintext _ $m');
      rv <- if $c = $c' then $m' else none;
    }
    return $rv
  };
}

-- Check that TT implements the cloned game interface, including its paired secret key.
noncomputable example : PKEROM.Scheme := TT

attribute [local ec_random] kg_ll randd_ll

theorem BasePKE_kg_ll : islossless BasePKE.kg := by islossless
theorem BasePKE_enc_ll : islossless BasePKE.enc := by islossless
theorem BasePKE_dec_ll : islossless BasePKE.dec := by islossless
module_var CO1.pk : pkey
module_var CO1.sk : skey
module_var CO1.counter : ℤ
module_var CO1.i : ℤ
module_var CO1.queried : List plaintext
module_var CO1.bad : Bool

module CO1 using (O : RO.RO_T) : Hash {
  proc get (x : plaintext) : randomness {
    var y : randomness;
    y <- default;
    if ($x ∉ $CO1.queried) {
      if ((($CO1.queried).length : ℤ) = $CO1.i) {
        _ <- call O.sample ($x);
        CO1.bad <- true;
      } else {
        y <- call O.get ($x);
      }
      CO1.queried <- $CO1.queried ++ [$x];
    } else {
      if (GaudisCrypt.EC.find (fun m => decide (m = $x)) $CO1.queried ≠ $CO1.i) {
        y <- call O.get ($x);
      }
    }
    CO1.counter <- $CO1.counter + 1;
    return $y
  };
}

theorem dout_ll {x : plaintext} : is_lossless (RO.dout x) := randd_ll
attribute [local ec_random] dout_ll

theorem RO_get_ll : islossless RO.RO.get := by
  islossless

theorem CO1_lossless : islossless CO1(RO.RO.asRO).get := by
  -- EC: by islossless.
  islossless

module Correctness_Adv1 using (O : RO.RO_T, A : PKEROM.CORR_ADV) {
  proc main' (pk : pkey, sk : skey, i : ℤ) : plaintext {
    var m : plaintext;
    CO1.i <- $i;
    _ <- call O.init ();
    CO1.counter <- 0;
    CO1.pk <- $pk;
    CO1.sk <- $sk;
    CO1.queried <- [];
    CO1.bad <- false;
    m <- call A(CO1(O)).find ($CO1.pk, ($CO1.pk, $CO1.sk));
    return $m
  };
  proc main () : Unit {
    var m : plaintext;
    CO1.pk, CO1.sk <- call BasePKE.kg ();
    m <- call Correctness_Adv1(O,A).main' ($CO1.pk, $CO1.sk, -1);
    _ <- call CO1(O).get ($m);
    return ()
  };
}

module B using (A : PKEROM.CORR_ADV, O : RO.RO_T) : Base.CORR_ADV {
  proc find (pk : pkey, sk : skey) : plaintext {
    var m : plaintext;
    CO1.i <$ dinter 0 qHC;
    m <- call Correctness_Adv1(O,A).main' ($pk, $sk, $CO1.i);
    _ <- call CO1(O).get ($m);
    return if 0 ≤ $CO1.i ∧ $CO1.i < (($CO1.queried).length : ℤ)
           then nth default $CO1.queried $CO1.i
           else head default ((Finset.univ : Finset plaintext).toList.filter
             (fun x => decide (x ∉ $CO1.queried)))
  };
  proc main () : Bool {
    var m : plaintext, r : randomness, c : ciphertext, m' : Option plaintext;
    CO1.pk, CO1.sk <- call BasePKE.kg ();
    m <- call B(A,O).find ($CO1.pk, $CO1.sk);
    r <- call O.get ($m);
    c <- enc $r $CO1.pk $m;
    m' <- call BasePKE.dec ($CO1.sk, $c);
    return decide ($m' ≠ some $m)
  };
}

-- Resume this theory in a new file. Gaudí matches section variables by name.
set_option hygiene false in
scoped macro "tt_variables" : command =>
  `(variable {plaintext randomness pkey skey ciphertext : Type}
    [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
    [Inhabited skey] [Inhabited ciphertext]
    [DecidableEq plaintext] [Fintype plaintext]
    (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
      (pkey := pkey) (skey := skey) (ciphertext := ciphertext)))

set_option hygiene false in
scoped macro "CorrCount(" adv:ident ", " extra:ident ")" : term =>
  `(∀ (O <: RO.RO_T {-$adv,-$extra, -CO1.pk, -CO1.sk, -CO1.i, -CO1.bad, -CO1.queried, -CO1.counter}),
    hoare[ $adv:ident(CO1(O)).find : §CO1.counter = 0 ==> §CO1.counter ≤ qHC ])

end MLKEM.Security.Specification.FO_TT
