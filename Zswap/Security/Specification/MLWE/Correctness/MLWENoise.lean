import Zswap.Security.Specification.MLWE.MLWEPKE

/-! MLWE_PKE_Hash.ec, noise_exp through parts_work. The rounding and
decoding assumptions remain explicit hypotheses for instantiation. -/

set_option ec.strict true
namespace Zswap.Security.Specification.MLWE_PKE_Hash
open GaudisCrypt GaudisCrypt.EC
open scoped Classical Matrix

variable {n : ℕ} {R seed : Type} [CommRing R] [Inhabited R] [Inhabited seed]
  {randomness pkey skey plaintext ciphertext : Type}
  [Inhabited randomness] [Inhabited pkey] [Inhabited skey]
  [Inhabited plaintext] [Inhabited ciphertext]
  (params : Params (n := n) (R := R) (seed := seed) (randomness := randomness)
    (pkey := pkey) (skey := skey) (plaintext := plaintext) (ciphertext := ciphertext))


noncomputable def noise_exp (a : matrix) (s e r e1 : vector) (e2 : R) (m : plaintext) : R :=
  let t := a *ᵥ s + e
  let u := aᵀ *ᵥ r + e1
  let v := (t ⬝ᵥ r) + e2 + m_encode m
  let (u', v') := c_decode (c_encode (u, v))
  v' - (s ⬝ᵥ u') - m_encode m

omit [Inhabited R] in
theorem matrix_props1 (a : matrix) (s e r : vector) :
    (a *ᵥ s + e) ⬝ᵥ r = ((s ᵥ* aᵀ) ⬝ᵥ r) + (e ⬝ᵥ r) := by
  -- EC: by rewrite dotpDl -mulmxTv trmxK.
  rw [add_dotProduct, Matrix.vecMul_transpose]

omit [Inhabited R] in
theorem matrix_props2 (s : vector) (a : matrix) (r e1 cu : vector) :
    s ⬝ᵥ (aᵀ *ᵥ r + e1 + cu) = ((s ᵥ* aᵀ) ⬝ᵥ r) + (s ⬝ᵥ e1) + (s ⬝ᵥ cu) := by
  -- EC: by rewrite !dotpDr dotpC dotp_mulmxv dotpC.
  rw [dotProduct_add, dotProduct_add, Matrix.dotProduct_mulVec]

structure NoiseParams (n : ℕ) (R : Type) where
  rnd_err_v : R → R
  rnd_err_u : MLWE.Vec n R → MLWE.Vec n R
  max_noise : ℤ
  under_noise_bound : R → ℤ → Bool
  cv_bound_max : ℤ

variable (N : NoiseParams n R)

def EncodeNoise : Prop :=
  ∀ u v, c_decode (c_encode (u,v)) = (u + N.rnd_err_u u, v + N.rnd_err_v v)

def GoodDecode : Prop :=
  ∀ m x, N.under_noise_bound x N.max_noise → m_decode (m_encode m + x) = m

def NoiseCommutes : Prop :=
  ∀ x y maxn b, N.under_noise_bound y b → N.under_noise_bound x (maxn - b) →
    N.under_noise_bound (x + y) maxn

omit [Inhabited R] [Inhabited seed] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited plaintext] [Inhabited ciphertext]

theorem noise_exp_val (encode_noise : EncodeNoise)
    (a : matrix) (s e r e1 : vector) (e2 : R) (m : plaintext) :
    noise_exp a s e r e1 e2 m =
      let t := a *ᵥ s + e
      let u := aᵀ *ᵥ r + e1
      let v := (t ⬝ᵥ r) + e2 + m_encode m
      let cu := N.rnd_err_u u
      let cv := N.rnd_err_v v
      (e ⬝ᵥ r) - (s ⬝ᵥ e1) - (s ⬝ᵥ cu) + e2 + cv := by
  -- EC: rewrite /noise_exp /= encode_noise /= matrix_props1 matrix_props2; ring.
  simp only [noise_exp, encode_noise _ _, matrix_props1, matrix_props2]
  ring

noncomputable def noise_exp_part1 (a : matrix) (s e r e1 : vector) (e2 : R) : R :=
  let u := aᵀ *ᵥ r + e1
  let cu := N.rnd_err_u u
  (e ⬝ᵥ r) - (s ⬝ᵥ e1) + e2 - (s ⬝ᵥ cu)

noncomputable def noise_exp_part2 (a : matrix) (s e r : vector) (e2 : R) (m : plaintext) : R :=
  let t := a *ᵥ s + e
  let v := (t ⬝ᵥ r) + e2 + m_encode m
  N.rnd_err_v v

theorem parts_work (encode_noise : EncodeNoise)
    (a : matrix) (s e r e1 : vector) (e2 : R) (m : plaintext) :
    noise_exp a s e r e1 e2 m =
      noise_exp_part1 a s e r e1 e2 + noise_exp_part2 a s e r e2 m := by
  -- EC: by rewrite noise_exp_val /noise_exp_part1 /noise_exp_part2 /=; ring.
  rw [noise_exp_val encode_noise]
  unfold noise_exp_part1 noise_exp_part2
  ring

def CVBoundValid : Prop :=
  ∀ a s e r e2 m, s ∈ L.dshort.support → e ∈ L.dshort.support →
    r ∈ L.dshort.support → e2 ∈ dshort_R.support →
    N.under_noise_bound (noise_exp_part2 a s e r e2 m) N.cv_bound_max

end Zswap.Security.Specification.MLWE_PKE_Hash
