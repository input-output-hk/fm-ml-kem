import Zswap.Security.Specification.MLWE.Correctness.MLWENoiseGames
import GaudisCrypt.Logic.ECCallFrame

/-! MLWE_PKE_Hash.ec, correctness_split, correctness_bound_aux and cv_max. -/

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

declare module A <: CORR_ADV {-Coins.kg, -Coins.enc, -CB.n1, -CB.n2}

theorem correctness_split (mem : VariableAssignment) (cv_bound : ℤ)
    (failprob1 failprob2 : ℝ) (encode_noise : EncodeNoise) (noise_commutes : NoiseCommutes)
    (bd1 : Pr[ CB(A).main () @ &mem :
      ¬N.under_noise_bound §CB.n1 (N.max_noise - cv_bound) ] ≤ failprob1)
    (bd2 : Pr[ CB(A).main () @ &mem :
      ¬N.under_noise_bound §CB.n2 cv_bound ] ≤ failprob2) :
    Pr[ CorrectnessAdvNoise(A).main () @ &mem : §res ] ≤ failprob1 + failprob2 := by
  -- EC: last by rewrite Pr[mu_or];smt(mu_bounded).
  refine le_trans ?_ (add_le_add bd1 bd2)
  -- EC: byequiv => //. proc; inline *. wp;call(_: true).
  byequiv; equiv_proc; stmt_wp; equiv_call (_ : True)
  -- EC: by auto => />; by smt(parts_work noise_commutes noise_preserved).
  ec_auto; ec_prep
  have hw := parts_work encode_noise
  have hh := fun x y => noise_commutes x y N.max_noise cv_bound
  simp only [hw]
  grind

theorem correctness_bound_aux (mem : VariableAssignment) (A_ll : islossless A.find) :
    Pr[ CB(A).main () @ &mem :
      ¬N.under_noise_bound §CB.n1 (N.max_noise - N.cv_bound_max) ] =
    Pr[ CorrectnessBound.main () @ &mem : §res ] := by
  -- EC: byequiv => //; proc; inline *. wp;call{1}(_: true ==> true). by auto => />.
  byequiv; equiv_proc; stmt_wp; equiv_call{1} A_ll
  ec_auto

theorem cv_max (mem : VariableAssignment) (cv_bound_valid : CVBoundValid) :
    Pr[ CB(A).main () @ &mem : ¬N.under_noise_bound §CB.n2 N.cv_bound_max ] = 0 := by
  -- EC: byphoare=> //. hoare; proc; inline *. wp;call(_: true).
  byphoare (: True ==> _); phoare_proc; simp only [ENNReal.ofReal_zero]; phoare_hoare
  stmt_wp; hoare_call (: True ==> True)
  all_goals first | exact hoareProc_true _ | ec_auto
  -- EC: by have /= := (cv_bound_valid (H sd) s e r e2 m Hs He Hr He2).
  ec_prep
  unfold CVBoundValid at cv_bound_valid
  grind

end Zswap.Security.Specification.MLWE_PKE_Hash
