import Zswap.Security.Specification.MLWE.MLWE

/-! MLWE_PKE_Hash.ec, lines 1–192. Deterministic operators with explicit
coins, their randomized wrappers and the scheme with ideal sampling. -/

set_option ec.strict true
namespace Zswap.Security.Specification.MLWE_PKE_Hash
open GaudisCrypt GaudisCrypt.EC
open scoped Classical Matrix

variable {n : ℕ} {R seed : Type} [CommRing R] [Inhabited R] [Inhabited seed]
  {randomness pkey skey plaintext ciphertext : Type}
  [Inhabited randomness] [Inhabited pkey] [Inhabited skey]
  [Inhabited plaintext] [Inhabited ciphertext]

theory_params where
  duni_R : SubProbability R
  duni_R_ll : is_lossless duni_R
  duni_R_fu : is_full duni_R
  duni_R_uni : is_uniform duni_R
  dshort_R : SubProbability R
  dshort_R_ll : is_lossless dshort_R
  H : seed → MLWE.Mat n R
  dseed : SubProbability seed
  dseed_ll : is_lossless dseed
  m_encode : plaintext → R
  m_decode : R → plaintext
  c_encode : MLWE.Vec n R × R → ciphertext
  c_decode : ciphertext → MLWE.Vec n R × R
  pk_encode : seed × MLWE.Vec n R → pkey
  sk_encode : MLWE.Vec n R → skey
  pk_decode : pkey → seed × MLWE.Vec n R
  sk_decode : skey → MLWE.Vec n R
  pk_encodeK : Function.LeftInverse pk_decode pk_encode
  sk_encodeK : Function.LeftInverse sk_decode sk_encode
  drand : SubProbability randomness
  drand_ll : is_lossless drand
  drand_fu : is_full drand
  drand_uni : is_uniform drand
  prg_kg : randomness → seed × MLWE.Vec n R × MLWE.Vec n R
  prg_enc : randomness → MLWE.Vec n R × MLWE.Vec n R × R

-- EC: clone import MLWE as MLWE_.
clone Zswap.Security.Specification.MLWE as L with
  n <- n, type R <- R, type seed <- seed,
  op duni_R <- duni_R, op dshort_R <- dshort_R, op H <- H, op dseed <- dseed
  proof * by first | exact duni_R_ll | exact duni_R_fu | exact duni_R_uni | exact dshort_R_ll | exact dseed_ll

abbrev vector := MLWE.Vec n R
abbrev matrix := MLWE.Mat n R
abbrev Scheme := PKE.Scheme (pkey := pkey) (skey := skey)
  (plaintext := plaintext) (ciphertext := ciphertext)
abbrev Adversary := PKE.Adversary (pkey := pkey) (plaintext := plaintext) (ciphertext := ciphertext)
abbrev CORR_ADV := PKE.CORR_ADV (pkey := pkey) (skey := skey) (plaintext := plaintext)

-- EC: op prg_kg_ideal = dlet dseed ... dlet dshort ... dmap dshort ...
noncomputable abbrev prg_kg_ideal := dprod dseed (dprod L.dshort L.dshort)
noncomputable abbrev prg_enc_ideal := dprod L.dshort (dprod L.dshort dshort_R)

theorem prg_kg_ideal_ll : is_lossless prg_kg_ideal :=
  dprod_ll dseed_ll (dprod_ll L.dshort_ll L.dshort_ll)
theorem prg_enc_ideal_ll : is_lossless prg_enc_ideal :=
  dprod_ll L.dshort_ll (dprod_ll L.dshort_ll dshort_R_ll)

noncomputable def kg (coins : randomness) : pkey × skey :=
  let (sd, s, e) := prg_kg coins
  let t := H sd *ᵥ s + e
  (pk_encode (sd, t), sk_encode s)

noncomputable def enc (coins : randomness) (pk : pkey) (m : plaintext) : ciphertext :=
  let (sd, t) := pk_decode pk
  let (r, e1, e2) := prg_enc coins
  let u := (H sd)ᵀ *ᵥ r + e1
  let v := (t ⬝ᵥ r) + e2 + m_encode m
  c_encode (u, v)

noncomputable def dec (sk : skey) (c : ciphertext) : Option plaintext :=
  let (u, v) := c_decode c
  some (m_decode (v - (sk_decode sk ⬝ᵥ u)))

module MLWE_PKE_HASH : Scheme {
  proc kg () : (pkey × skey) {
    var r : randomness, pk : pkey, sk : skey;
    r <$ drand;
    pk, sk <- kg $r;
    return ($pk, $sk)
  };
  proc enc (pk : pkey, m : plaintext) : ciphertext {
    var rr : randomness, c : ciphertext;
    rr <$ drand;
    c <- enc $rr $pk $m;
    return $c
  };
  proc dec (sk : skey, c : ciphertext) : (Option plaintext) {
    var mo : Option plaintext;
    mo <- dec $sk $c;
    return $mo
  };
}

module MLWE_PKE_HASH_PROC : Scheme {
  proc kg () : (pkey × skey) {
    var sd : seed, s : vector, e : vector, t : vector;
    sd <$ dseed;
    s <$ L.dshort;
    e <$ L.dshort;
    t <- H $sd *ᵥ $s + $e;
    return (pk_encode ($sd, $t), sk_encode $s)
  };
  proc enc (pk : pkey, m : plaintext) : ciphertext {
    var sd : seed, t : vector, r : vector, e1 : vector, e2 : R, u : vector, v : R;
    sd, t <- pk_decode $pk;
    r <$ L.dshort;
    e1 <$ L.dshort;
    e2 <$ dshort_R;
    u <- (H $sd)ᵀ *ᵥ $r + $e1;
    v <- ($t ⬝ᵥ $r) + $e2 + m_encode $m;
    return c_encode ($u, $v)
  };
  proc dec (sk : skey, c : ciphertext) : (Option plaintext) {
    var u : vector, v : R;
    u, v <- c_decode $c;
    return some (m_decode ($v - (sk_decode $sk ⬝ᵥ $u)))
  };
}

end Zswap.Security.Specification.MLWE_PKE_Hash
