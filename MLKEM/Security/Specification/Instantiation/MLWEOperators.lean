import MLKEM.Security.Specification.Algebra.NTTVector
import MLKEM.Equivalence.Gaudi.GaudiVector
import MLKEM.Equivalence.Libcrux.Codecs.Keys.Roundtrip

/-! MLKEMSecurity.ec, lines 957–1040. The coefficient-domain operators
and the NTT specification agree pointwise on the same coins. The
matrix arguments include both orientations of the sampler. -/

namespace MLKEM.Security.Specification.Formosa
open Models.Gaudi Security.Specification.Rq Equivalence.Gaudi

variable [Params]

theorem pk_encodeK (rho : Seed) (v : PolyVec) :
    (pkEncode rho v).2 = rho ∧ invnttv (decode12Vec (pkEncode rho v).1) = v := by
  simp [pkEncode, Equivalence.Libcrux.Packing.roundtrip, invnttvK]

theorem sk_encodeK (v : PolyVec) : invnttv (decode12Vec (skEncode v)) = v := by
  simp [skEncode, Equivalence.Libcrux.Packing.roundtrip, invnttvK]

theorem check_ek_encode (rho : Seed) (v : PolyVec) : checkEk (pkEncode rho v) = true := by
  simp [checkEk, pkEncode, Equivalence.Libcrux.Packing.roundtrip]

theorem dec_sampler_dec (sk : PKVec) (ct : Ciphertext) :
    Models.Functional.KPKE.decrypt sk ct = decrypt sk ct := by
  have he := comm_ntt_dotp (invnttv (decode12Vec sk)) (decodeU ct.1)
  rw [nttvK] at he
  simp only [Models.Functional.KPKE.decrypt, decrypt, ← he, invnttK]
  rfl

variable [Keccak]

private theorem matrix_at (rho : Seed) (tr : Bool) (a : PolyMat)
    (h : Models.Functional.matrix rho tr = some a) (i j : ℕ) (hi : i < kvec) (hj : j < kvec) :
    (if tr then Models.Functional.sampleNTT rho i j else Models.Functional.sampleNTT rho j i) = some a[i][j] := by
  let cell := fun x y => if tr then Models.Functional.sampleNTT rho x y else Models.Functional.sampleNTT rho y x
  let row := fun x => Vector.ofFnM fun y : Fin kvec => cell x y.val
  exact (ofFnSome (cell i) _).mp ((ofFnSome row a).mp h i hi) j hj

theorem matrix_ntt (t : MatrixTotal) (rho : Seed) :
    Models.Functional.matrix rho false = some ((matrix rho).map nttv) := by
  obtain ⟨a,ha⟩ := t rho false
  rw [matrix, ha]
  congr 1
  apply Vector.ext
  intro i hi
  simp [nttvK]

theorem matrix_transpose_ntt (t : MatrixTotal) (rho : Seed) :
    Models.Functional.matrix rho true = some ((transpose (matrix rho)).map nttv) := by
  obtain ⟨a,ha⟩ := t rho false
  obtain ⟨b,hb⟩ := t rho true
  rw [matrix, ha, hb]
  apply congrArg some
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  have ea : Models.Functional.sampleNTT rho i j = some a[j][i] := matrix_at rho false a ha j i hj hi
  have eb : Models.Functional.sampleNTT rho i j = some b[i][j] := matrix_at rho true b hb i j hi hj
  simpa [transpose, nttv, invnttv, nttK] using Option.some.inj (eb.symm.trans ea)

theorem kg_sampler_kg (t : MatrixTotal) (d : Seed) :
    Models.Functional.KPKE.keygen d = some (kg (prgKG d)) := by
  simp only [Models.Functional.KPKE.keygen, matrix_ntt t, kg, prgKG, pkEncode, skEncode,
    comm_nttv_add, comm_nttv_mmul]
  rfl

theorem enc_sampler_enc (t : MatrixTotal) (pk : PublicKey) (m r : Seed) :
    Models.Functional.KPKE.encrypt pk m r = some (encrypt pk m (prgEnc r)) := by
  have he := comm_ntt_dotp (invnttv (decode12Vec pk.1)) (noiseVec eta1 r 0)
  rw [nttvK] at he
  simp only [Models.Functional.KPKE.encrypt, matrix_transpose_ntt t, Option.bind_eq_bind, Option.bind_some, encrypt, prgEnc, ← comm_nttv_mmul,
    invnttvK, ← he, invnttK]
  rfl

/-- Key relation and validation guards used by the CCA coupling. -/
theorem keygen_eq (t : MatrixTotal) (d z : Seed) :
    source.keygen d z =
      ((kg (prgKG d)).1, (kg (prgKG d)).2, (kg (prgKG d)).1, hPk (kg (prgKG d)).1, z) ∧
    checkEk (source.keygen d z).1 = true ∧ checkDk (source.keygen d z).2 = true := by
  have he : checkEk (kg (prgKG d)).1 = true := by
    unfold kg prgKG
    exact check_ek_encode _ _
  simp [source, Models.Functional.keygen, kg_sampler_kg t, checkDk, he]

theorem enc_eq (t : MatrixTotal) (pk : PublicKey) (m : Seed) (kr : Reply) :
    source.encaps pk m kr = (encrypt pk m (prgEnc kr.2), kr.1) := by
  simp [source, enc_sampler_enc t]

theorem dec_eq (t : MatrixTotal) (sk : PKVec) (pk : PublicKey) (z : Seed)
    (ct : Ciphertext) (kr : Reply) :
    source.decaps (sk,pk,hPk pk,z) ct kr =
      if encrypt pk (decrypt sk ct) (prgEnc kr.2) = ct then kr.1 else rejectKey z ct := by
  simp only [source, dec_sampler_dec, enc_sampler_enc t, Option.getD_some]
  split <;> simp_all

end MLKEM.Security.Specification.Formosa
