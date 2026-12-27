import MLKEM.Security.Specification.MLWE.Correctness.MLWENoiseGames

/-! MLWE_PKE_Hash.ec, correctness_noise. -/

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

  (N : NoiseParams n R)

attribute [local ec_random] L.dshort_ll L.duni_ll dseed_ll dshort_R_ll duni_R_ll drand_ll

declare module A <: CORR_ADV {-Coins.kg, -Coins.enc}

theorem ideal_noise (mem : VariableAssignment) (good_decode : GoodDecode) :
    Pr[ PKE.Correctness_Adv(MLWE_PKE_HASH_PROC,A).main () @ &mem : §res ] ≤
    Pr[ CorrectnessAdvNoise(A).main () @ &mem : §res ] := by
  -- EC: byequiv => //. proc. inline {1} 4. inline {1} 3. inline {1} 1.
  byequiv; equiv_proc; stmt_inline*
  -- EC: swap {1} 10 -8. swap {1} [11..12] -5.
  -- Each pair of procedure arguments is one assignment here.
  stmt_swap{1} 9 -7; stmt_swap{1} [10..11] -3
  -- EC: by call(_: true);auto => />; smt(get_setE sk_encodeK pk_encodeK).
  stmt_wp; equiv_call (_ : True)
  equiv_auto; ec_prep
  have hp : ∀ x, pk_decode (pk_encode x) = x := pk_encodeK
  have hs : ∀ x, sk_decode (sk_encode x) = x := sk_encodeK
  simp only [hp, hs, noise_exp]
  have hg (m : plaintext) (x : R) (h : N.under_noise_bound (x - m_encode m) N.max_noise) :
      m_decode x = m := by
    simpa using good_decode m (x - m_encode m) h
  grind

theorem correctness_noise (mem : VariableAssignment) (good_decode : GoodDecode) :
    Pr[ PKE.Correctness_Adv(MLWE_PKE_HASH,A).main () @ &mem : §res ] ≤
    Pr[ CorrectnessAdvNoise(A).main () @ &mem : §res ] +
    Pr[ PRG_KG.IND(PRG_KG.PRGr,DC_KG(A)).main () @ &mem : §res ] -
      Pr[ PRG_KG.IND(PRG_KG.PRGi,DC_KG(A)).main () @ &mem : §res ] +
    Pr[ PRG_ENC.IND(PRG_ENC.PRGr,DC_ENC(A)).main () @ &mem : §res ] -
      Pr[ PRG_ENC.IND(PRG_ENC.PRGi,DC_ENC(A)).main () @ &mem : §res ] := by
  -- EC: have CPROC := (corr_proc A &m). ... last by smt().
  linarith only [corr_proc mem, ideal_noise mem good_decode]

end MLKEM.Security.Specification.MLWE_PKE_Hash
