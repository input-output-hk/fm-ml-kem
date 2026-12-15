import Zswap.Models.Gaudi.Keccak

/-! For SHAKE128 with a 34-byte input, lane 4 holds two message bytes
and the domain byte. Its high bytes vanish, including the aligned triple
used by the ML-KEM rejection sampler in Keccak1600_Orbit.ec. -/

namespace Zswap.Models.Gaudi.FIPS202

private theorem getD_ofFn {α : Type} {n i : Nat} (f : Fin n → α) (d : α) (hi : i < n) :
    (Vector.ofFn f).getD i d = f ⟨i,hi⟩ := by
  simp [Vector.getD, Array.getD, hi]

private theorem lane4_small {input : List UInt8} (h : input.length = 34) :
    ((absorb 168 0x1f input).getD 4 0).toNat < 256^4 := by
  rw [absorb_short (by omega), injectBlock, getD_ofFn _ _ (by decide)]
  simp only [Vector.getElem_replicate, UInt64.zero_xor]
  change (pack (padded 168 0x1f input) 32).toNat < 256^4
  have h₀ := UInt8.toNat_lt (input[32]'(by omega))
  have h₁ := UInt8.toNat_lt (input[33]'(by omega))
  simp [pack, padded, h]
  omega

theorem padding {input : List UInt8} (h : input.length = 34) {i : Nat}
    (hi : 36 ≤ i) (hj : i < 40) :
    (output 168 (absorb 168 0x1f input)).getD i 0 = 0 := by
  rw [output, getD_ofFn _ _ (by omega)]
  change UInt8.ofNat (((absorb 168 0x1f input).getD (i/8) 0).toNat / 256^(i%8)) = 0
  rw [show i / 8 = 4 by omega, Nat.div_eq_of_lt (lt_of_lt_of_le (lane4_small h)
    (Nat.pow_le_pow_right (by decide) (by omega)))]
  rfl

end Zswap.Models.Gaudi.FIPS202
