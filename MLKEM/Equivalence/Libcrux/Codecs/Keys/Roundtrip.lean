import MLKEM.Equivalence.Libcrux.Codecs.Keys.Packing

/-! Encoding a vector of field elements into 12-bit digits and decoding
the resulting bytes recovers every coefficient in the original order. -/

namespace MLKEM.Equivalence.Libcrux.Packing
open Models.Gaudi
variable [Params]

def flat (v : PolyVec) : Vector Nat (256*kvec) :=
  Vector.ofFn fun i => ((v.getD (i.val / 256) zeroPoly).getD (i.val % 256) 0).val

def atFlat (v : PolyVec) (i : Nat) := (flat v).getD i 0

theorem atFlat_lt (v : PolyVec) (i : Nat) (h : i < 256*kvec) : atFlat v i < 3329 := by
  rw [atFlat, getD _ _ h, flat, Vector.getElem_ofFn]
  exact ZMod.val_lt _

theorem encoded (v : PolyVec) (i : Nat) (hi : i < 384*kvec) :
    input (encode12Vec v) i = bits 12 8 (8*i) (atFlat v) % 256 := by
  rw [input, getD _ _ hi]
  unfold encode12Vec encodeVec byteEncode
  simp only [Vector.getElem_ofFn]
  rfl

theorem encodedDigits (v : PolyVec) (i : Nat) (hi : i < 128*kvec) :
    digit (encode12Vec v) (2*i) = atFlat v (2*i) ∧
    digit (encode12Vec v) (2*i+1) = atFlat v (2*i+1) := by
  have a := atFlat_lt v (2*i) (by omega)
  have b := atFlat_lt v (2*i+1) (by omega)
  let x := atFlat v (2*i)
  let y := atFlat v (2*i+1)
  have out : input (encode12Vec v) (3*i) = x%256 ∧
      input (encode12Vec v) (3*i+1) = x/256 + y%16*16 ∧
      input (encode12Vec v) (3*i+2) = y/16 := by
    unfold x y
    rw [encoded _ _ (by omega), encoded _ _ (by omega), encoded _ _ (by omega),
      encodeLo, encodeMid _ _ (by omega), encodeHi _ _ (by omega)]
    exact ⟨by omega, by omega, by omega⟩
  have r := readPair (encode12Vec v) i hi
  rw [out.1, out.2.1, out.2.2] at r
  have lo : x%256 + (x/256 + y%16*16)%16*256 = x := by unfold x y; omega
  have hi' : (x/256 + y%16*16)/16 + y/16*16 = y := by unfold x y; omega
  rw [lo, hi', Nat.mod_eq_of_lt (show x < q from a), Nat.mod_eq_of_lt (show y < q from b)] at r
  exact r

theorem digitAt (v : PolyVec) (i : Nat) (hi : i < 256*kvec) :
    digit (encode12Vec v) i = atFlat v i := by
  obtain ⟨a,b⟩ := encodedDigits v (i/2) (by omega)
  rcases show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega with h | h
  · rw [h]; exact a
  · rw [h]; exact b

theorem digitIndex (v : PolyVec) (i j : Nat) (hi : i < kvec) (hj : j < 256) :
    digit (encode12Vec v) (256*i+j) = v[i][j].val := by
  have le : 256*i+j < 256*kvec := by omega
  rw [digitAt _ _ le, atFlat, getD _ _ le, flat, Vector.getElem_ofFn]
  simp only [show (256*i+j)/256 = i by omega, show (256*i+j)%256 = j by omega,
    getD _ _ hi, getD _ _ hj]

theorem roundtrip (v : PolyVec) : decode12Vec (encode12Vec v) = v := by
  apply Vector.ext
  intro i hi
  apply Vector.ext
  intro j hj
  apply ZMod.val_injective
  have eq := digitIndex v i j hi hj
  have le : 256*i+j < 256*kvec := by omega
  simpa only [digit, coeffs, getD _ _ le, Vector.getElem_ofFn,
    show (256*i+j)/256 = i by omega, show (256*i+j)%256 = j by omega,
    getD _ _ hi, getD _ _ hj] using eq

end MLKEM.Equivalence.Libcrux.Packing
