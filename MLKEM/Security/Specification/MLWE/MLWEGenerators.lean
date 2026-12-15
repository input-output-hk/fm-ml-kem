import MLKEM.Security.Specification.MLWE.MLWEPKE
import MLKEM.Security.Specification.Games.FLPRG
import GaudisCrypt.Lib.EC.DProd

/-! MLWE_PKE_Hash.ec, PRG_KG, PRG_ENC and the four distinguishers.
Pack the six private fields into two triples, one per generator. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.MLWE_PKE_Hash
open GaudisCrypt GaudisCrypt.EC
open scoped Classical Matrix

variable {n : ℕ} {R seed : Type} [CommRing R] [Inhabited R] [Inhabited seed]
  {randomness pkey skey plaintext ciphertext : Type}
  [Inhabited randomness] [Inhabited pkey] [Inhabited skey]
  [Inhabited plaintext] [Inhabited ciphertext]
  (cloneName : String) (params : Params (n := n) (R := R) (seed := seed) (randomness := randomness)
    (pkey := pkey) (skey := skey) (plaintext := plaintext) (ciphertext := ciphertext))

attribute [local ec_random] L.dshort_ll L.duni_ll dseed_ll dshort_R_ll duni_R_ll drand_ll

abbrev KGOut := seed × vector × vector
abbrev EncOut := vector × vector × R

clone MLKEM.Security.Specification.FLPRG as PRG_KG with
  type seed <- randomness, type output <- KGOut, op prg <- prg_kg,
  op dseed <- drand, op dout <- prg_kg_ideal

clone MLKEM.Security.Specification.FLPRG as PRG_ENC with
  type seed <- randomness, type output <- EncOut, op prg <- prg_enc,
  op dseed <- drand, op dout <- prg_enc_ideal

module_var Coins.kg : KGOut
module_var Coins.enc : EncOut

module MLWE_PKE_HASH_PRG : Scheme {
  proc kg () : (pkey × skey) {
    var t : vector;
    t <- H ($Coins.kg).1 *ᵥ ($Coins.kg).2.1 + ($Coins.kg).2.2;
    return (pk_encode (($Coins.kg).1, $t), sk_encode ($Coins.kg).2.1)
  };
  proc enc (pk : pkey, m : plaintext) : ciphertext {
    var sd : seed, t : vector, u : vector, v : R;
    sd, t <- pk_decode $pk;
    u <- (H $sd)ᵀ *ᵥ ($Coins.enc).1 + ($Coins.enc).2.1;
    v <- ($t ⬝ᵥ ($Coins.enc).1) + ($Coins.enc).2.2 + m_encode $m;
    return c_encode ($u, $v)
  };
  proc dec (sk : skey, c : ciphertext) : (Option plaintext) {
    return dec $sk $c
  };
}

module D_KG using (A : Adversary) : PRG_KG.Distinguisher {
  proc distinguish (x : KGOut) : Bool {
    var coins : randomness, b : Bool;
    Coins.kg <- $x;
    coins <$ drand;
    Coins.enc <- prg_enc $coins;
    b <- call PKE.CPA(MLWE_PKE_HASH_PRG,A).main ();
    return $b
  };
}

module D_ENC using (A : Adversary) : PRG_ENC.Distinguisher {
  proc distinguish (x : EncOut) : Bool {
    var b : Bool;
    Coins.kg <$ prg_kg_ideal;
    Coins.enc <- $x;
    b <- call PKE.CPA(MLWE_PKE_HASH_PRG,A).main ();
    return $b
  };
}

module DC_KG using (A : CORR_ADV) : PRG_KG.Distinguisher {
  proc distinguish (x : KGOut) : Bool {
    var coins : randomness, b : Bool;
    Coins.kg <- $x;
    coins <$ drand;
    Coins.enc <- prg_enc $coins;
    b <- call PKE.Correctness_Adv(MLWE_PKE_HASH_PRG,A).main ();
    return $b
  };
}

module DC_ENC using (A : CORR_ADV) : PRG_ENC.Distinguisher {
  proc distinguish (x : EncOut) : Bool {
    var b : Bool;
    Coins.kg <$ prg_kg_ideal;
    Coins.enc <- $x;
    b <- call PKE.Correctness_Adv(MLWE_PKE_HASH_PRG,A).main ();
    return $b
  };
}

-- Factor EC's rndsem* for three draws into two binary equiv_rnd_dprod steps.
module Paired : Scheme {
  proc kg () : (pkey × skey) {
    var sd : seed, se : vector × vector, t : vector;
    sd <$ dseed;
    se <$ dprod L.dshort L.dshort;
    t <- H $sd *ᵥ ($se).1 + ($se).2;
    return (pk_encode ($sd, $t), sk_encode ($se).1)
  };
  proc enc (pk : pkey, m : plaintext) : ciphertext {
    var sd : seed, t : vector, r : vector, ee : vector × R, u : vector, v : R;
    sd, t <- pk_decode $pk;
    r <$ L.dshort;
    ee <$ dprod L.dshort dshort_R;
    u <- (H $sd)ᵀ *ᵥ $r + ($ee).1;
    v <- ($t ⬝ᵥ $r) + ($ee).2 + m_encode $m;
    return c_encode ($u, $v)
  };
  proc dec (sk : skey, c : ciphertext) : (Option plaintext) {
    return dec $sk $c
  };
}

end MLKEM.Security.Specification.MLWE_PKE_Hash
