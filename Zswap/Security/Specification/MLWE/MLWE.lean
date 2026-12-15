import Zswap.Security.Specification.MLWE.MLWEDistributions
import Zswap.Security.Specification.Games.PKE_ROM

/-! MLWE.ec through MLWE_H. The challenge bit selects the independent
pair when true and the noisy linear pair when false. -/

set_option ec.strict true
namespace Zswap.Security.Specification.MLWE
open GaudisCrypt GaudisCrypt.EC
open scoped Classical Matrix

variable {n : ℕ} {R seed : Type} [CommRing R] [Inhabited R] [Inhabited seed]

theory_params where
  duni_R : SubProbability R
  duni_R_ll : is_lossless duni_R
  duni_R_fu : is_full duni_R
  duni_R_uni : is_uniform duni_R
  dshort_R : SubProbability R
  dshort_R_ll : is_lossless dshort_R
  H : seed → Mat n R
  dseed : SubProbability seed
  dseed_ll : is_lossless dseed

-- EC: op duni = dvector duni_R.
noncomputable abbrev duni := dvector duni_R n
noncomputable abbrev dshort := dvector dshort_R n
noncomputable abbrev duni_matrix := dmatrix duni_R n

theorem duni_R_funi : is_funiform duni_R := is_full_funiform duni_R_fu duni_R_uni
theorem duni_ll : is_lossless duni := dvector_ll duni_R_ll n
theorem duni_fu : is_full duni := dvector_fu duni_R_fu n
theorem duni_funi : is_funiform duni := dvector_funi duni_R_funi n
theorem duni_uni : is_uniform duni := funi_uni duni_funi
theorem dshort_ll : is_lossless dshort := dvector_ll dshort_R_ll n
theorem duni_matrix_ll : is_lossless duni_matrix := dmatrix_ll duni_R_ll n
theorem duni_matrix_fu : is_full duni_matrix := dmatrix_fu duni_R_fu n
theorem duni_matrix_funi : is_funiform duni_matrix := dmatrix_funi duni_R_funi n
theorem duni_matrix_uni : is_uniform duni_matrix := funi_uni duni_matrix_funi

abbrev vector := Vec n R
abbrev matrix := Mat n R

moduletype Adv_T {
  proc guess (a : matrix, t : vector, uv : vector × R) -> Bool;
}

-- EC names both the theory and its un-hashed game MLWE.
set_option linter.dupNamespace false in
module MLWE using (Adv : Adv_T) {
  proc main (b : Bool) : Bool {
    var s : vector, e : vector, a : matrix, u0 : vector, u1 : vector,
      t : vector, e' : R, v0 : R, v1 : R, b' : Bool;
    a <$ duni_matrix;
    s <$ dshort;
    e <$ dshort;
    u0 <- $a *ᵥ $s + $e;
    u1 <$ duni;
    t <$ duni;
    e' <$ dshort_R;
    v0 <- ($t ⬝ᵥ $s) + $e';
    v1 <$ duni_R;
    b' <- call Adv.guess ($a, $t, if $b then ($u1, $v1) else ($u0, $v0));
    return $b'
  };
}

moduletype HAdv_T {
  proc guess (sd : seed, t : vector, uv : vector × R) -> Bool;
}

module MLWE_H using (Adv : HAdv_T) {
  proc main (tr : Bool, b : Bool) : Bool {
    var sd : seed, s : vector, e : vector, a : matrix, u0 : vector, u1 : vector,
      t : vector, e' : R, v0 : R, v1 : R, b' : Bool;
    sd <$ dseed;
    s <$ dshort;
    e <$ dshort;
    a <- if $tr then (H $sd)ᵀ else H $sd;
    u0 <- $a *ᵥ $s + $e;
    u1 <$ duni;
    t <$ duni;
    e' <$ dshort_R;
    v0 <- ($t ⬝ᵥ $s) + $e';
    v1 <$ duni_R;
    b' <- call Adv.guess ($sd, $t, if $b then ($u1, $v1) else ($u0, $v0));
    return $b'
  };
}

end Zswap.Security.Specification.MLWE
