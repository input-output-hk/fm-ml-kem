import MLKEM.Security.Specification.Algebra.Codec
import MLKEM.Security.Specification.Instantiation.MLWEInstantiation

/-! MLKEMSecurity.ec, encode_noise, good_decode and cv_bound_valid.
All thresholds are integer bounds on centered residues. -/

namespace MLKEM.Security.Specification.Formosa
open Security.Specification.Rq Security.Specification.Codec Models.Gaudi

def norm (x : Coeff) := min x.val (q - x.val)

theorem norm_add (a b : Coeff) : norm (a + b) ≤ norm a + norm b := by
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  simp only [norm, ZMod.val_add, q] at *
  omega

theorem good_bit (x : Coeff) (b : ℕ) (hb : b < 2) (hx : norm x ≤ 831) :
    compress 1 (decompress 1 b + x) = b := by
  have ha := ZMod.val_lt x
  interval_cases b <;>
    simp only [compress, decompress, roundRatio, norm, ZMod.val_add, ZMod.val_natCast,
      q, Nat.reducePow] at * <;> omega

set_option maxRecDepth 8192 in
private theorem round_residue : ∀ i : Fin 3329, ∀ d : Fin 2,
    let w := 2 ^ (4 + d.val)
    let c := roundRatio (roundRatio (i.val * w) 3329 % w * 3329) w
    let a := (c % 3329 + (3329 - i.val)) % 3329
    min a (3329-a) ≤ roundRatio 3329 (2^(4+d.val+1)) := by decide +kernel

theorem rounding (x : Coeff) (d : ℕ) (hd : d = 4 ∨ d = 5) :
    norm (decompress d (compress d x) - x) ≤ roundRatio q (2^(d+1)) := by
  by_cases h : x = 0
  · subst x
    rcases hd with rfl | rfl <;> decide +kernel
  haveI : NeZero x := ⟨h⟩
  unfold norm
  rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero, decompress, ZMod.val_natCast]
  rcases hd with rfl | rfl
  · exact round_residue ⟨x.val, ZMod.val_lt x⟩ 0
  · exact round_residue ⟨x.val, ZMod.val_lt x⟩ 1

theorem good_message (m : Seed) (x : Poly) (h : ∀ i (hi : i < 256), norm x[i] ≤ 831) :
    encode1 (polyAdd (decode1 m) x) = m := by
  have he : (polyAdd (decode1 m) x).map (compress 1) = byteDecode 1 m 256 := by
    apply Vector.ext
    intro i hi
    simp only [decode1, polyAdd, Vector.getElem_map, Vector.getElem_zipWith]
    exact good_bit _ _ (decoded_lt 1 m i hi) (h i hi)
  rw [encode1, he, encode_decode 1 (by decide) (by decide)]

variable [Params]

theorem decodeV_encodeV (v : Poly) :
    decodeV (encodeV v) = v.map (fun x => decompress dv (compress dv x)) := by
  have hp : 0 < dv := by have := dv_vals; omega
  rw [decodeV, encodeV, decode_encode dv hp (by omega) _ (by
    intro i hi
    rw [Vector.getElem_map]
    exact Nat.mod_lt _ (by positivity)), Vector.map_map]
  rfl

theorem decodeU_encodeU (u : PolyVec) : decodeU (encodeU u) = roundedU u := by
  have hp : 0 < du := by unfold du; split <;> decide
  have len : du * (256*kvec) = 8 * (32*du*kvec) := by ring
  unfold decodeU encodeU decodeVec encodeVec
  dsimp only
  rw [decode_encode du hp len _ (by
    intro i hi
    rw [Vector.getElem_ofFn]
    exact Nat.mod_lt _ (pow_pos (by decide : 0 < 2) du))]
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  simp only [roundedU, Vector.getElem_ofFn, Vector.getElem_map,
    at_index _ _ (show 256*i+j < 256*kvec by omega)]
  rw [Nat.mul_add_div (by decide : 256 > 0), Nat.div_eq_of_lt hj, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hj, at_index _ _ hi, at_index _ _ hj]

end MLKEM.Security.Specification.Formosa
