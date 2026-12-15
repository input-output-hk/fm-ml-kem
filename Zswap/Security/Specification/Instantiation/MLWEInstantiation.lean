import Zswap.Security.Specification.Instantiation.MLWEOperators
import Zswap.Security.Specification.Algebra.RqVectors
import Zswap.Security.Specification.Statements

/-! MLKEMSecurity.ec, MLWEPKEHash clone. Transport the two polynomial
distributions along the coefficient equivalence. The short polynomial
is defined directly by Formosa's byte-sampling characterization. -/

namespace Zswap.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi
open scoped Classical Matrix

theorem map_lossless {α β : Type} {d : SubProbability α} (hd : is_lossless d) (f : α → β) :
    is_lossless (d >>= fun a => pure (f a)) := by
  rw [is_lossless_iff_expected, SubProbability.expected_bind]
  simp only [expected_pure]
  exact (is_lossless_iff_expected _).mp hd

def ofFnEquiv (n : ℕ) {α : Type} : (Fin n → α) ≃ Vector α n where
  toFun := Vector.ofFn
  invFun v i := v[i.val]
  left_inv f := by funext i; simp
  right_inv v := by apply Vector.ext; intro i hi; simp

noncomputable def duni_R : SubProbability AlgR := uniformPoly >>= fun v => pure (poly2polyr v)
noncomputable def dshort_R : SubProbability AlgR := shortPoly >>= fun v => pure (poly2polyr v)

theorem duni_R_ll : is_lossless duni_R :=
  map_lossless (map_lossless (MLWE.dvector_ll uniform_ll 256) Vector.ofFn) poly2polyr

theorem dshort_R_ll : is_lossless dshort_R :=
  map_lossless (map_lossless dnbytes_ll (samplePolyCBD 2)) poly2polyr

set_option maxRecDepth 5000 in
theorem duni_R_mass (a : Fin 256 → Coeff) :
    duni_R.1 {coeffEquiv (ofFnEquiv 256 a)} =
      (MLWE.dvector SubProbability.uniform 256).1 {a} :=
  (map_mu1_inj uniformPoly coeffEquiv.injective (ofFnEquiv 256 a)).trans
    (map_mu1_inj (MLWE.dvector SubProbability.uniform 256) (ofFnEquiv 256).injective a)

theorem duni_R_fu : is_full duni_R := by
  intro x
  obtain ⟨v,rfl⟩ := coeffEquiv.surjective x
  obtain ⟨a,rfl⟩ := (ofFnEquiv 256).surjective v
  rw [duni_R_mass]
  exact MLWE.dvector_fu uniform_fu 256 a

theorem duni_R_uni : is_uniform duni_R := by
  apply funi_uni
  intro x y
  obtain ⟨v,rfl⟩ := coeffEquiv.surjective x
  obtain ⟨w,rfl⟩ := coeffEquiv.surjective y
  obtain ⟨a,rfl⟩ := (ofFnEquiv 256).surjective v
  obtain ⟨b,rfl⟩ := (ofFnEquiv 256).surjective w
  rw [duni_R_mass, duni_R_mass]
  exact MLWE.dvector_funi uniform_funi 256 a b

variable [p : Models.Gaudi.Params] [Keccak]

noncomputable def mlwe : MLWE_PKE_Hash.Params (n := kvec) (R := AlgR)
    (seed := Seed) (randomness := Seed) (plaintext := Seed)
    (pkey := PublicKey) (skey := PKVec) (ciphertext := Ciphertext) where
  duni_R := duni_R
  duni_R_ll := duni_R_ll
  duni_R_fu := duni_R_fu
  duni_R_uni := duni_R_uni
  dshort_R := dshort_R
  dshort_R_ll := dshort_R_ll
  H rho := poly2almat (matrix rho)
  dseed := srand
  dseed_ll := srand_ll
  m_encode m := poly2polyr (decode1 m)
  m_decode x := encode1 (polyr2poly x)
  c_encode c := (encodeU (alg2poly c.1), encodeV (polyr2poly c.2))
  c_decode c := (poly2alg (decodeU c.1), poly2polyr (decodeV c.2))
  pk_encode x := pkEncode x.1 (alg2poly x.2)
  sk_encode v := skEncode (alg2poly v)
  pk_decode pk := (pk.2, poly2alg (invnttv (decode12Vec pk.1)))
  sk_decode sk := poly2alg (invnttv (decode12Vec sk))
  pk_encodeK := by
    rintro ⟨rho,v⟩
    simp only [(pk_encodeK rho (alg2poly v)).1, (pk_encodeK rho (alg2poly v)).2, alg2polyK]
  sk_encodeK := by
    intro v
    simp only [sk_encodeK, alg2polyK]
  drand := srand
  drand_ll := srand_ll
  drand_fu := srand_fu
  drand_uni := srand_uni
  prg_kg d := ((prgKG d).1, poly2alg (prgKG d).2.1, poly2alg (prgKG d).2.2)
  prg_enc r := (poly2alg (prgEnc r).1, poly2alg (prgEnc r).2.1, poly2polyr (prgEnc r).2.2)


theorem kg_eq (d : Seed) : MLWE_PKE_Hash.kg mlwe d = kg (prgKG d) := by
  change (pkEncode (prgKG d).1 (alg2poly
      (poly2almat (matrix (prgKG d).1) *ᵥ poly2alg (prgKG d).2.1 + poly2alg (prgKG d).2.2)),
    skEncode (alg2poly (poly2alg (prgKG d).2.1))) = _
  rw [← poly2alg_mmul, ← poly2alg_add, poly2algK, poly2algK]
  rfl

theorem encrypt_eq (pk : PublicKey) (m r : Seed) :
    MLWE_PKE_Hash.enc mlwe r pk m = encrypt pk m (prgEnc r) := by
  change (encodeU (alg2poly
    ((poly2almat (matrix pk.2))ᵀ *ᵥ poly2alg (prgEnc r).1 + poly2alg (prgEnc r).2.1)),
    encodeV (polyr2poly
      ((poly2alg (invnttv (decode12Vec pk.1)) ⬝ᵥ poly2alg (prgEnc r).1) +
        poly2polyr (prgEnc r).2.2 + poly2polyr (decode1 m)))) = _
  rw [← poly2almat_trmx, ← poly2alg_mmul, ← poly2alg_add, poly2algK,
    ← poly2alg_dot, ← addE, ← addE, poly2polyrK]
  rfl

theorem decrypt_eq (sk : PKVec) (ct : Ciphertext) :
    MLWE_PKE_Hash.dec mlwe sk ct = some (decrypt sk ct) := by
  change some (encode1 (polyr2poly (poly2polyr (decodeV ct.2) -
    (poly2alg (invnttv (decode12Vec sk)) ⬝ᵥ poly2alg (decodeU ct.1))))) = _
  rw [← poly2alg_dot, ← subE, poly2polyrK]
  rfl

theorem transform_eq (qHK : ℕ) :
    MLWE_PKE_Hash.transform mlwe (parameters qHK) = parameters qHK := by
  have hk : MLWE_PKE_Hash.kg mlwe = fun d => kg (prgKG d) := funext kg_eq
  have he : MLWE_PKE_Hash.enc mlwe = fun r pk m => encrypt pk m (prgEnc r) :=
    funext fun r => funext fun pk => funext fun m => encrypt_eq pk m r
  have hd : MLWE_PKE_Hash.dec mlwe = fun sk ct => some (decrypt sk ct) :=
    funext fun sk => funext (decrypt_eq sk)
  simp only [MLWE_PKE_Hash.transform, hk, he, hd]
  rfl

end Zswap.Security.Specification.Formosa
