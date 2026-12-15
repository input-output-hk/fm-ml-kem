import Zswap.Security.Specification.Instantiation.MLWECodec

/-! Discharge the four assumptions of the generic MLWE correctness
bound. The probability of the remaining noise event stays explicit. -/

namespace Zswap.Security.Specification.Formosa
open Security.Specification.Rq Models.Gaudi
open scoped Matrix

@[irreducible] def withinBound (p : Poly) (k : ℤ) := p.toList.all fun x => decide ((norm x : ℤ) ≤ k)

theorem within_iff (p : Poly) (k : ℤ) :
    withinBound p k = true ↔ ∀ i : Fin 256, (norm p[i.val] : ℤ) ≤ k := by
  simp only [withinBound, List.all_eq_true, Vector.mem_toList_iff, Vector.mem_iff_getElem,
    decide_eq_true_eq]
  constructor
  · intro h i
    exact h _ ⟨i.val,i.isLt,rfl⟩
  · rintro h _ ⟨i,hi,rfl⟩
    exact h ⟨i,hi⟩

variable [Params]

def noiseParams : MLWE_PKE_Hash.NoiseParams kvec AlgR where
  rnd_err_v v := poly2polyr ((polyr2poly v).map fun x => decompress dv (compress dv x)) - v
  rnd_err_u u := poly2alg (roundedU (alg2poly u)) - u
  max_noise := 831
  cv_bound_max := roundRatio q (2^(dv+1))
  under_noise_bound v := withinBound (polyr2poly v)

theorem noise_commutes : MLWE_PKE_Hash.NoiseCommutes noiseParams := by
  intro x y m b hy hx
  change withinBound (polyr2poly y) b = true at hy
  change withinBound (polyr2poly x) (m-b) = true at hx
  change withinBound (polyr2poly (x+y)) m = true
  have ha : polyr2poly (x+y) = polyAdd (polyr2poly x) (polyr2poly y) := by
    rw [add_lift, polyr2polyK, polyr2polyK]
  rw [ha]
  simp only [within_iff] at hy hx ⊢
  intro i
  specialize hx i
  specialize hy i
  rw [polyAdd, Vector.getElem_zipWith]
  have := norm_add (polyr2poly x)[i.val] (polyr2poly y)[i.val]
  omega

theorem cv_max (v : AlgR) :
    noiseParams.under_noise_bound (noiseParams.rnd_err_v v) noiseParams.cv_bound_max = true := by
  let p := polyr2poly v
  let w := p.map fun x => decompress dv (compress dv x)
  have he : polyr2poly (poly2polyr w - v) = sub w p := by
    rw [sub_lift, show poly2polyr p = v from polyr2polyK v]
  change withinBound (polyr2poly (poly2polyr w - v)) (roundRatio q (2^(dv+1))) = true
  rw [he, within_iff]
  intro i
  simp only [sub, polyAdd, polyNeg, w, Vector.getElem_zipWith, Vector.getElem_map]
  rw [← sub_eq_add_neg]
  exact Int.ofNat_le.mpr (rounding p[i.val] dv dv_vals)

variable [Keccak]

theorem cv_bound_valid : MLWE_PKE_Hash.CVBoundValid mlwe noiseParams := by
  intro a s e r e2 m _ _ _ _
  exact cv_max _

theorem encode_noise : MLWE_PKE_Hash.EncodeNoise mlwe noiseParams := by
  intro u v
  change (poly2alg (decodeU (encodeU (alg2poly u))),
      poly2polyr (decodeV (encodeV (polyr2poly v)))) =
    (u + (poly2alg (roundedU (alg2poly u)) - u),
      v + (poly2polyr ((polyr2poly v).map fun x => decompress dv (compress dv x)) - v))
  rw [decodeU_encodeU, decodeV_encodeV, add_sub_cancel, add_sub_cancel]

theorem good_decode : MLWE_PKE_Hash.GoodDecode mlwe noiseParams := by
  intro m x hx
  change withinBound (polyr2poly x) 831 = true at hx
  change encode1 (polyr2poly (poly2polyr (decode1 m) + x)) = m
  have he : polyr2poly (poly2polyr (decode1 m) + x) = polyAdd (decode1 m) (polyr2poly x) := by
    rw [add_lift, polyr2polyK]
  rw [he]
  apply good_message
  intro i hi
  exact_mod_cast ((within_iff _ _).mp hx) ⟨i,hi⟩

end Zswap.Security.Specification.Formosa
