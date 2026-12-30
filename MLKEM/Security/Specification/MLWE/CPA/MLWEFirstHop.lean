import MLKEM.Security.Specification.MLWE.MLWEPKE

/-! MLWE_PKE_Hash.ec, lines 371–502. In B1 the public vector comes
from the challenge. In B2 the ciphertext comes from the challenge.
The local deterministic procedures kg and enc of B1/B2 are inlined. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.MLWE_PKE_Hash
open GaudisCrypt GaudisCrypt.EC
open scoped Classical Matrix

variable {n : ℕ} {R seed : Type} [CommRing R] [Inhabited R] [Inhabited seed]
  {randomness pkey skey plaintext ciphertext : Type}
  [Inhabited randomness] [Inhabited pkey] [Inhabited skey]
  [Inhabited plaintext] [Inhabited ciphertext]
  (params : Params (n := n) (R := R) (seed := seed) (randomness := randomness)
    (pkey := pkey) (skey := skey) (plaintext := plaintext) (ciphertext := ciphertext))

attribute [local ec_random] L.dshort_ll L.duni_ll dseed_ll dshort_R_ll duni_R_ll drand_ll

module MLWE_PKE_HASH1 : Scheme {
  proc kg () : (pkey × skey) {
    var sd : seed, s : vector, t : vector;
    sd <$ dseed;
    s <$ L.dshort;
    t <$ L.duni;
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

module B1 using (A : Adversary) : L.HAdv_T {
  proc guess (sd : seed, _t : vector, uv : vector × R) : Bool {
    var pk : pkey, sk : skey, m0 : plaintext, m1 : plaintext, c : ciphertext, b : Bool, b' : Bool;
    pk, sk <- (pk_encode ($sd, ($uv).1), default);
    m0, m1 <- call A.choose ($pk);
    b <$ dbool;
    c <- call MLWE_PKE_HASH1.enc ($pk, if $b then $m1 else $m0);
    b' <- call A.guess ($c);
    return decide ($b' = $b)
  };
}

module MLWE_PKE_HASH2 : Scheme {
  proc kg () : (pkey × skey) {
    var sd : seed, s : vector, t : vector;
    sd <$ dseed;
    s <$ L.dshort;
    t <$ L.duni;
    return (pk_encode ($sd, $t), sk_encode $s)
  };
  proc enc (pk : pkey, m : plaintext) : ciphertext {
    var a : matrix, u : vector, v : R;
    a <- (H (pk_decode $pk).1)ᵀ;
    u <$ L.duni;
    v <$ duni_R;
    return c_encode ($u, $v + m_encode $m)
  };
  proc dec (sk : skey, c : ciphertext) : (Option plaintext) {
    var u : vector, v : R;
    u, v <- c_decode $c;
    return some (m_decode ($v - (sk_decode $sk ⬝ᵥ $u)))
  };
}

module B2 using (A : Adversary) : L.HAdv_T {
  proc guess (sd : seed, t : vector, uv : vector × R) : Bool {
    var pk : pkey, sk : skey, m0 : plaintext, m1 : plaintext, c : ciphertext, b : Bool, b' : Bool;
    pk, sk <- (pk_encode ($sd, $t), default);
    m0, m1 <- call A.choose ($pk);
    b <$ dbool;
    c <- c_encode (($uv).1, ($uv).2 + m_encode (if $b then $m1 else $m0));
    b' <- call A.guess ($c);
    return decide ($b' = $b)
  };
}

declare module A <: Adversary

theorem hop1_left (mem : VariableAssignment) :
    Pr[ PKE.CPA(MLWE_PKE_HASH_PROC,A).main () @ &mem : §res ] =
    Pr[ L.MLWE_H(B1(A)).main (false,false) @ &mem : §res ] := by
  -- EC: byequiv => //. proc; inline *.
  byequiv
  equiv_proc; stmt_inline*
  -- EC: wp; call(:true); auto => /=. call (:true); wp.
  stmt_wp; equiv_call (_ : True)
  equiv_auto
  equiv_call (_ : True)
  stmt_wp
  -- EC: by rnd{2}; wp; do 3! rnd{2}; auto; smt(duni_ll).
  equiv_rnd{2}; stmt_wp; iterate 3 equiv_rnd{2}
  equiv_auto
  ec_prep
  have hu := (is_lossless_iff_expected _).mp L.duni_ll
  have hs := (is_lossless_iff_expected _).mp L.dshort_ll
  have hr := (is_lossless_iff_expected _).mp duni_R_ll
  have he := (is_lossless_iff_expected _).mp dshort_R_ll
  grind

theorem hop1_right (mem : VariableAssignment) :
    Pr[ L.MLWE_H(B1(A)).main (false,true) @ &mem : §res ] =
    Pr[ PKE.CPA(MLWE_PKE_HASH1,A).main () @ &mem : §res ] := by
  -- EC: proc;inline *. wp; call(:true); auto => /=. call(:true); wp => /=.
  byequiv
  equiv_proc; stmt_inline*
  stmt_wp; equiv_call (_ : True)
  equiv_auto
  equiv_call (_ : True)
  stmt_wp
  -- EC: rnd{1}; wp; do 2! rnd{1}. by rnd; wp; rnd{1}; auto; smt(duni_ll dshort_ll).
  equiv_rnd{1}; stmt_wp; iterate 2 equiv_rnd{1}
  equiv_rnd; stmt_wp; equiv_rnd{1}
  equiv_auto; ec_prep
  have hu := (is_lossless_iff_expected _).mp L.duni_ll
  have hs := (is_lossless_iff_expected _).mp L.dshort_ll
  have hr := (is_lossless_iff_expected _).mp duni_R_ll
  have he := (is_lossless_iff_expected _).mp dshort_R_ll
  grind

end MLKEM.Security.Specification.MLWE_PKE_Hash
