import Zswap.Security.Specification.MLWE.Correctness.MLWENoiseBound
import Zswap.Security.Specification.MLWE.Correctness.MLWEDecryption

/-! MLWE_PKE_Hash.ec, correctness_theorem. -/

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

theorem correctness_theorem (mem : VariableAssignment) (encode_noise : EncodeNoise)
    (good_decode : GoodDecode) (noise_commutes : NoiseCommutes) (cv_bound_valid : CVBoundValid)
    (A_ll : islossless A.find) :
    Pr[ PKE.Correctness_Adv(MLWE_PKE_HASH,A).main () @ &mem : §res ] ≤
    Pr[ CorrectnessBound.main () @ &mem : §res ] +
    |Pr[ PRG_KG.IND(PRG_KG.PRGr,DC_KG(A)).main () @ &mem : §res ] -
      Pr[ PRG_KG.IND(PRG_KG.PRGi,DC_KG(A)).main () @ &mem : §res ]| +
    |Pr[ PRG_ENC.IND(PRG_ENC.PRGr,DC_ENC(A)).main () @ &mem : §res ] -
      Pr[ PRG_ENC.IND(PRG_ENC.PRGi,DC_ENC(A)).main () @ &mem : §res ]| := by
  -- EC: have /= CSPLIT := (correctness_split &m cv_bound_max
  -- EC:   (Pr[ CorrectnessBound.main() @ &m : res]) 0%r _ _).
  have h := correctness_split mem N.cv_bound_max _ 0 encode_noise noise_commutes
    (correctness_bound_aux mem A_ll).le (cv_max mem cv_bound_valid).le
  -- EC: have CPROC := (correctness_noise A &m). by smt().
  refine le_trans (correctness_noise mem good_decode) ?_
  rw [add_zero] at h
  refine le_trans (le_of_eq ?_) (add_le_add (add_le_add h (le_abs_self _)) (le_abs_self _))
  ring

end Zswap.Security.Specification.MLWE_PKE_Hash
