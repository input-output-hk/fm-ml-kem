import MLKEM.Security.Specification.FO_UU.UUCorrectness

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

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

/-! FO_MLKEM.ec 1–126. Extend the UU theory in place so the proof
uses the same two oracle tables and the same base PKE. -/

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

clone MLKEM.Security.Specification.KEM_ROM as KEMROM with
  type in_t <- plaintext × pkhash, type out_t <- key × randomness,
  type pkey <- pkey, type skey <- (pkey × skey) × K, type key <- key,
  type ciphertext <- ciphertext, op dkey <- dkey
  proof * by first | exact dkey_ll | exact dkey_uni | exact dkey_fu

clone GaudisCrypt.EC.PROM.FullRO as RO with
  type in_t <- plaintext × pkhash, type out_t <- key × randomness,
  op dout <- fun _ => dprod dkey randd, type d_in_t <- Unit, type d_out_t <- Bool

abbrev KHash := @POracle (plaintext × pkhash) (key × randomness)
module_var CountH.c_h : ℤ

module CountH using (H : KHash) {
  proc init () : Unit {
    CountH.c_h <- 0;
    return ()
  };
  proc get (x : plaintext × pkhash) : (key × randomness) {
    var r : key × randomness;
    r <- call H.get ($x);
    CountH.c_h <- $CountH.c_h + 1;
    return $r
  };
}

module FO_K using (H : KHash) : (KEM.Scheme (pkey := pkey)
    (skey := (pkey × skey) × K) (ciphertext := ciphertext) (key := key)) {
  proc kg () : (pkey × ((pkey × skey) × K)) {
    var kp : pkey × skey, k : K;
    kp <$ kg;
    k <$ dK;
    return (($kp).1, ($kp, $k))
  };
  proc enc (pk : pkey) : (ciphertext × key) {
    var m : plaintext, r : randomness, c : ciphertext, k : key;
    m <$ dplaintext;
    k, r <- call H.get (($m, pkh $pk));
    c <- FO_UU.enc $r $pk $m;
    return ($c, $k)
  };
  proc dec (sk : (pkey × skey) × K, c : ciphertext) : (Option key) {
    var m' : Option plaintext, c' : ciphertext, ks : key, r : randomness, kn : key;
    m' <- FO_UU.dec ($sk).1.2 $c;
    ks, r <- call H.get ((@oget plaintext _ $m', pkh ($sk).1.1));
    kn <- F ($sk).2 $c;
    c' <- FO_UU.enc $r ($sk).1.1 (@oget plaintext _ $m');
    return if $m' ≠ none ∧ $c' = $c then some $ks else some $kn
  };
}

module UU_L using (O1 : RO1.RO_T, O2 : RO2.RO_T) : (KEM.Scheme (pkey := pkey)
    (skey := (pkey × skey) × K) (ciphertext := ciphertext) (key := key)) {
  proc kg = UU(KEMROMx2.RO_x2(O1,O2)).kg;
  proc enc = UU(KEMROMx2.RO_x2(O1,O2)).enc;
  proc dec (sk : (pkey × skey) × K, c : ciphertext) : (Option key) {
    var m' : Option plaintext, r : randomness, c' : ciphertext, rv : Option plaintext, k : key;
    rv <- none;
    m' <- FO_UU.dec ($sk).1.2 $c;
    _ <- call O1.sample (@oget plaintext _ $m');
    _ <- call O2.sample (@oget plaintext _ $m');
    if ($m' ≠ none) {
      r <- call O1.get (@oget plaintext _ $m');
      c' <- FO_UU.enc $r ($sk).1.1 (@oget plaintext _ $m');
      rv <- if $c = $c' then $m' else none;
    }
    if ($rv = none) {
      k <- F ($sk).2 $c;
    } else {
      k <- call O2.get (@oget plaintext _ $m');
    }
    return some $k
  };
}

module Correctness_L using (O1 : RO1.RO_T, O2 : RO2.RO_T) {
  proc main () : Bool {
    var pk : pkey, sk : (pkey × skey) × K, c : ciphertext, k : key, k' : Option key;
    _ <- call O1.init ();
    _ <- call O2.init ();
    pk, sk <- call UU_L(O1,O2).kg ();
    c, k <- call UU_L(O1,O2).enc ($pk);
    k' <- call UU_L(O1,O2).dec ($sk, $c);
    return decide ($k' ≠ some $k)
  };
}

-- EC: lemma go_parametric_corr_lro &m.
theorem go_parametric_corr_lro (mem : VariableAssignment) :
    Pr[ KEMROMx2.Correctness(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU).main () @ &mem : §res ] =
    Pr[ Correctness_L(RO1.LRO,RO2.LRO).main () @ &mem : §res ] := by
  -- EC: seq 1 2 : (={RO1.RO.m,RO2.RO.m}); 1: by inline *;sim.
  byequiv
  equiv_proc
  equiv_seq 1 2 : (={RO1.RO.m,RO2.RO.m})
  · stmt_inline*; equiv_sim
  -- EC: seq 1 1 : (#pre /\ ={pk,sk}); 1: by sim.
  equiv_seq 1 1 : (={RO1.RO.m,RO2.RO.m,pk,sk})
  · stmt_inline*; ec_auto
  -- EC: seq 1 1 : (#pre /\ ={c,k}); 1: by sim.
  equiv_seq 1 1 : (={RO1.RO.m,RO2.RO.m,sk,c,k})
  · stmt_inline*; ec_auto
  stmt_inline*; stmt_sp; stmt_if
  · ec_auto
  · equiv_seq 7 6 : (={RO2.RO.m,k,sk0,c0} ∧ §m'{1} = §rv{2} ∧
        (§rv{2} ≠ none → §m'{1} = §m'{2}))
    · ec_auto; ec_progress
    stmt_if
    · ec_auto
    · ec_auto
    · ec_auto; ec_progress
  · stmt_sp; stmt_if
    · ec_auto
    · ec_auto
    · ec_auto; ec_progress
end MLKEM.Security.Specification.FO_UU
