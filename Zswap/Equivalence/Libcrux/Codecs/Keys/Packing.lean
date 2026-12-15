import Zswap.Models.Gaudi.Serialization

/-! The pure codec collects individual bits. Grouping them into pairs of
12-bit coefficients exposes the same byte offsets used by portable Rust.
`digit` includes the reduction performed by the cast to ZMod 3329. -/

namespace Zswap.Equivalence.Libcrux.Packing
open Models.Gaudi

def bits (width size start : Nat) (f : Nat → Nat) :=
  ((List.range size).map fun j =>
    f ((start+j)/width) / 2^((start+j)%width) % 2 * 2^j).sum

theorem decodeLo (f : Nat → Nat) (i : Nat) (h : f (3*i) < 256) :
    bits 8 12 (12*(2*i)) f = f (3*i) + f (3*i+1)%16 * 256 := by
  rw [show 12*(2*i) = 8*(3*i) by omega]
  simp only [bits, show List.range 12 = [0,1,2,3,4,5,6,7,8,9,10,11] by rfl,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_add_div (by decide : 8 > 0),
    Nat.mul_add_mod, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.add_zero]
  omega

theorem decodeHi (f : Nat → Nat) (i : Nat) (h : f (3*i+1) < 256) :
    bits 8 12 (12*(2*i+1)) f = f (3*i+1)/16 + f (3*i+2)%256 * 16 := by
  rw [show 12*(2*i+1) = 8*(3*i)+12 by omega]
  simp only [bits, show List.range 12 = [0,1,2,3,4,5,6,7,8,9,10,11] by rfl,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_assoc, Nat.reduceAdd,
    Nat.mul_add_div (by decide : 8 > 0),
    Nat.mul_add_mod, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.add_zero]
  omega

theorem encodeLo (f : Nat → Nat) (i : Nat) :
    bits 12 8 (8*(3*i)) f = f (2*i)%256 := by
  rw [show 8*(3*i) = 12*(2*i) by omega]
  simp only [bits, show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_add_div (by decide : 12 > 0),
    Nat.mul_add_mod, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.add_zero]
  omega

theorem encodeMid (f : Nat → Nat) (i : Nat) (h : f (2*i) < 4096) :
    bits 12 8 (8*(3*i+1)) f = f (2*i)/256 + f (2*i+1)%16 * 16 := by
  rw [show 8*(3*i+1) = 12*(2*i)+8 by omega]
  simp only [bits, show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_assoc, Nat.reduceAdd,
    Nat.mul_add_div (by decide : 12 > 0),
    Nat.mul_add_mod, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.add_zero]
  omega

theorem encodeHi (f : Nat → Nat) (i : Nat) (h : f (2*i+1) < 4096) :
    bits 12 8 (8*(3*i+2)) f = f (2*i+1)/16 := by
  rw [show 8*(3*i+2) = 12*(2*i)+16 by omega]
  simp only [bits, show List.range 8 = [0,1,2,3,4,5,6,7] by rfl,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_assoc, Nat.reduceAdd,
    Nat.mul_add_div (by decide : 12 > 0),
    Nat.mul_add_mod, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow, Nat.add_zero]
  omega

theorem getD {α : Type} {n i : Nat} (v : Vector α n) (a : α) (h : i < n) :
    v.getD i a = v[i] := by
  unfold Vector.getD Array.getD
  rw [dif_pos (by simpa using h)]
  rfl

variable [Params]

def coeffs (b : PKVec) : Vector Nat (256*kvec) :=
  Vector.ofFn fun i =>
    (((decode12Vec b).getD (i.val / 256) zeroPoly).getD (i.val % 256) 0).val

theorem decoded (b : PKVec) (i : Nat) (h : i < 256*kvec) :
    (coeffs b).getD i 0 = bits 8 12 (12*i) (fun j => (b.getD j 0).toNat) % q := by
  have hi : i / 256 < kvec := by omega
  have hj : i % 256 < 256 := by omega
  simp only [getD _ _ h, coeffs, Vector.getElem_ofFn, getD _ _ hi, getD _ _ hj,
    decode12Vec, decodeVec, Nat.div_add_mod, byteDecode, ZMod.val_natCast]
  rfl

def digit (b : PKVec) (i : Nat) := (coeffs b).getD i 0
def input (b : PKVec) (i : Nat) := (b.getD i 0).toNat
def output (b : PKVec) (i : Nat) := ((encode12Vec (decode12Vec b)).getD i 0).toNat

theorem input_lt (b : PKVec) (i : Nat) : input b i < 256 := UInt8.toNat_lt _

theorem digit_lt (b : PKVec) {i : Nat} (h : i < 256*kvec) : digit b i < 3329 := by
  rw [digit, decoded b i h]
  exact Nat.mod_lt _ (by decide)

theorem readPair (b : PKVec) (i : Nat) (h : i < 128*kvec) :
    digit b (2*i) = (input b (3*i) + input b (3*i+1)%16 * 256) % q ∧
    digit b (2*i+1) = (input b (3*i+1)/16 + input b (3*i+2) * 16) % q := by
  unfold digit
  rw [decoded b _ (by omega), decoded b _ (by omega)]
  change bits 8 12 _ (input b) % q = _ ∧ bits 8 12 _ (input b) % q = _
  rw [decodeLo _ _ (input_lt _ _), decodeHi _ _ (input_lt _ _),
    Nat.mod_eq_of_lt (input_lt b (3*i+2))]
  exact ⟨rfl, rfl⟩

theorem written (b : PKVec) (i : Nat) (hi : i < 384*kvec) :
    output b i = bits 12 8 (8*i) (digit b) % 256 := by
  rw [output, getD _ _ hi]
  unfold encode12Vec encodeVec byteEncode
  simp only [Vector.getElem_ofFn]
  rfl

theorem writePair (b : PKVec) (i : Nat) (h : i < 128*kvec) :
    output b (3*i) = digit b (2*i)%256 ∧
    output b (3*i+1) = digit b (2*i)/256 + digit b (2*i+1)%16 * 16 ∧
    output b (3*i+2) = digit b (2*i+1)/16 := by
  have h₀ := digit_lt b (i := 2*i) (by omega)
  have h₁ := digit_lt b (i := 2*i+1) (by omega)
  rw [written b _ (by omega), written b _ (by omega), written b _ (by omega),
    encodeLo, encodeMid _ _ (by omega), encodeHi _ _ (by omega)]
  exact ⟨by omega, by omega, by omega⟩

end Zswap.Equivalence.Libcrux.Packing
