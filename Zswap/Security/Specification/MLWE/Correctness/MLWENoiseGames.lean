import Zswap.Security.Specification.MLWE.Correctness.MLWENoise
import Zswap.Security.Specification.MLWE.Correctness.MLWECorrectnessGenerators

/-! MLWE_PKE_Hash.ec, CorrectnessAdvNoise, CB and CorrectnessBound.
Only CB.n1 and CB.n2 are observed outside the experiment. Its other
fields are local to main, as in CorrectnessAdvNoise. -/

set_option ec.strict true
namespace Zswap.Security.Specification.MLWE_PKE_Hash
open GaudisCrypt GaudisCrypt.EC
open scoped Classical Matrix

variable {n : ℕ} {R seed : Type} [CommRing R] [Inhabited R] [Inhabited seed]
  {randomness pkey skey plaintext ciphertext : Type}
  [Inhabited randomness] [Inhabited pkey] [Inhabited skey]
  [Inhabited plaintext] [Inhabited ciphertext]
  (cloneName : String) (params : Params (n := n) (R := R) (seed := seed) (randomness := randomness)
    (pkey := pkey) (skey := skey) (plaintext := plaintext) (ciphertext := ciphertext))

  (N : NoiseParams n R)

attribute [local ec_random] L.dshort_ll L.duni_ll dseed_ll dshort_R_ll duni_R_ll drand_ll

module CorrectnessAdvNoise using (A : CORR_ADV) {
  proc main () : Bool {
    var sd : seed, a : matrix, r : vector, s : vector, e : vector, e1 : vector, e2 : R, m : plaintext;
    sd <$ dseed;
    a <- H $sd;
    r <$ L.dshort;
    s <$ L.dshort;
    e <$ L.dshort;
    e1 <$ L.dshort;
    e2 <$ dshort_R;
    m <- call A.find (pk_encode ($sd, $a *ᵥ $s + $e), sk_encode $s);
    return !(N.under_noise_bound (noise_exp $a $s $e $r $e1 $e2 $m) N.max_noise)
  };
}

module_var CB.n1 : R
module_var CB.n2 : R

module CB using (A : CORR_ADV) {
  proc main () : Unit {
    var sd : seed, a : matrix, r : vector, s : vector, e : vector, e1 : vector, e2 : R, m : plaintext;
    sd <$ dseed;
    a <- H $sd;
    r <$ L.dshort;
    s <$ L.dshort;
    e <$ L.dshort;
    e1 <$ L.dshort;
    e2 <$ dshort_R;
    m <- call A.find (pk_encode ($sd, $a *ᵥ $s + $e), sk_encode $s);
    CB.n1 <- @noise_exp_part1 n R _ N $a $s $e $r $e1 $e2;
    CB.n2 <- noise_exp_part2 $a $s $e $r $e2 $m;
    return ()
  };
}

module CorrectnessBound {
  proc main () : Bool {
    var sd : seed, a : matrix, r : vector, s : vector, e : vector, e1 : vector, e2 : R;
    sd <$ dseed;
    a <- H $sd;
    r <$ L.dshort;
    s <$ L.dshort;
    e <$ L.dshort;
    e1 <$ L.dshort;
    e2 <$ dshort_R;
    return !(N.under_noise_bound (noise_exp_part1 $a $s $e $r $e1 $e2)
      (N.max_noise - N.cv_bound_max))
  };
}

end Zswap.Security.Specification.MLWE_PKE_Hash
