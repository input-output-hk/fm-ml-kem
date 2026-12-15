import MLKEM.Equivalence.Libcrux.Noise.BinomialInner

/-! Each extracted chunk body reads a little-endian word, sums masked
bit columns without overflowing U32 and runs its fixed number of writes. -/

namespace MLKEM.Equivalence.Libcrux.Binomial
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

variable {n : Nat}

def src (xs : Bytes n) (i : Nat) := (xs.getD i 0).toNat

theorem castByte (a : U8) : (UScalar.cast .U32 a).val = a.val := by
  change (a.bv.setWidth 32).toNat = a.bv.toNat
  have h : a.bv.toNat < 256 := a.bv.isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

theorem getByte {xs : Bytes n} {s : Slice U8} {off : Nat}
    (h : ChunkReads (src xs) off s) (j : Nat) (hj : j < s.val.length)
    (x : U8) (hx : x = s.val[j]) : (UScalar.cast .U32 x).val = chunk xs off j := by
  rw [castByte, hx, ← getElem!_pos s.val j hj, h j hj]
  rfl

theorem andVal (a b : U32) : (a &&& b).val = (a.val &&& b.val) :=
  BitVec.toNat_and _ _

theorem orVal (a b : U32) : (a ||| b).val = (a.val ||| b.val) :=
  BitVec.toNat_or _ _

theorem appendByte {b : Nat → Nat} {m : Nat} {u t v y : U32}
    (hu : Joined b m u.val) (hm : m ≤ 3) (lt : b m < 256)
    (ht : t.val = b m) (hv : v.val = (t.val <<< (8*m)) % U32.size)
    (hy : y.val = (u ||| v).val) : Joined b (m+1) y.val := by
  have sm : b m <<< (8*m) < U32.size := by
    rw [show U32.size = 2^32 by scalar_tac]
    exact (Nat.shiftLeft_lt (n := 8) lt).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [hy, orVal, hv, ht, Nat.mod_eq_of_lt sm]
  exact more hu lt

def process2 (chunk_number : Usize) (byte_chunk : Slice U8) (iter1 : Enum Chunks)
    (sampled_i16s : Data) : Result (EnumFlow Chunks Data) := do
  let i ← Slice.index_usize byte_chunk 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← Slice.index_usize byte_chunk 1#usize
  let i3 ← lift (UScalar.cast .U32 i2)
  let i4 ← i3 <<< 8#i32
  let i5 ← lift (i1 ||| i4)
  let i6 ← Slice.index_usize byte_chunk 2#usize
  let i7 ← lift (UScalar.cast .U32 i6)
  let i8 ← i7 <<< 16#i32
  let i9 ← lift (i5 ||| i8)
  let i10 ← Slice.index_usize byte_chunk 3#usize
  let i11 ← lift (UScalar.cast .U32 i10)
  let i12 ← i11 <<< 24#i32
  let random_bits_as_u32 ← lift (i9 ||| i12)
  let even_bits ← lift (random_bits_as_u32 &&& 1431655765#u32)
  let i13 ← random_bits_as_u32 >>> 1#i32
  let odd_bits ← lift (i13 &&& 1431655765#u32)
  let coin_toss_outcomes ← even_bits + odd_bits
  let iter2 ←
    core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepU32)
      { start := 0#u32, «end» := 32#u32 } 4#usize
  let out ←
    sampling.sample_from_binomial_distribution_2_loop0_loop0 iter2
      sampled_i16s chunk_number coin_toss_outcomes
  .ok (.cont (iter1, out))

def process3 (chunk_number : Usize) (byte_chunk : Slice U8) (iter1 : Enum Chunks)
    (sampled_i16s : Data) : Result (EnumFlow Chunks Data) := do
  let i ← Slice.index_usize byte_chunk 0#usize
  let i1 ← lift (UScalar.cast .U32 i)
  let i2 ← Slice.index_usize byte_chunk 1#usize
  let i3 ← lift (UScalar.cast .U32 i2)
  let i4 ← i3 <<< 8#i32
  let i5 ← lift (i1 ||| i4)
  let i6 ← Slice.index_usize byte_chunk 2#usize
  let i7 ← lift (UScalar.cast .U32 i6)
  let i8 ← i7 <<< 16#i32
  let random_bits_as_u24 ← lift (i5 ||| i8)
  let first_bits ← lift (random_bits_as_u24 &&& 2396745#u32)
  let i9 ← random_bits_as_u24 >>> 1#i32
  let second_bits ← lift (i9 &&& 2396745#u32)
  let i10 ← random_bits_as_u24 >>> 2#i32
  let third_bits ← lift (i10 &&& 2396745#u32)
  let i11 ← first_bits + second_bits
  let coin_toss_outcomes ← i11 + third_bits
  let iter2 ←
    core.iter.traits.iterator.Iterator.step_by.trait_default
      (core.iter.traits.iterator.IteratorRange core.iter.range.StepI32)
      { start := 0#i32, «end» := 24#i32 } 6#usize
  let out ←
    sampling.sample_from_binomial_distribution_3_loop0_loop0 iter2
      sampled_i16s chunk_number coin_toss_outcomes
  .ok (.cont (iter1, out))

theorem process2_spec (xs : Bytes n) (k : Usize) (s : Slice U8) (r : Enum Chunks)
    (a : Data) (hk : k.val < 32) (len : s.val.length = 4)
    (hs : ChunkReads (src xs) (4*k.val) s) (ha : Prefix (delta xs 2) (8*k.val) a) :
    process2 k s r a ⦃ z => ∃ a', z = .cont (r, a') ∧ Prefix (delta xs 2) (8*(k.val+1)) a' ⦄ := by
  unfold process2
  step*
  · rw [even_bits_post1, odd_bits_post1, andVal, andVal]
    have h₀ : (random_bits_as_u32.val &&& (1431655765#u32).val) ≤ 1431655765 := Nat.and_le_right
    have h₁ : (i13.val &&& (1431655765#u32).val) ≤ 1431655765 := Nat.and_le_right
    scalar_tac
  · have hc : coin_toss_outcomes.val = sum2 random_bits_as_u32.val := by
      rw [coin_toss_outcomes_post, even_bits_post1, odd_bits_post1, andVal, andVal, i13_post1]
      rfl
    let b := chunk xs (4*k.val)
    have lt (i) : b i < 256 := UInt8.toNat_lt _
    have x : Joined b 1 i1.val := by
      rw [i1_post, getByte hs 0 (by omega) i i_post]
      exact base b (lt _)
    have y : Joined b 2 i5.val :=
      appendByte (t := i3) (v := i4) x (by decide) (lt 1) (by rw [i3_post]; exact getByte hs 1 (by omega) i2 i2_post)
        i4_post1 i5_post1
    have z : Joined b 3 i9.val :=
      appendByte (t := i7) (v := i8) y (by decide) (lt 2) (by rw [i7_post]; exact getByte hs 2 (by omega) i6 i6_post)
        i8_post1 i9_post1
    have w : Joined b 4 random_bits_as_u32.val :=
      appendByte (t := i11) (v := i12) z (by decide) (lt 3)
        (by rw [i11_post]; exact getByte hs 3 (by omega) i10 i10_post)
        i12_post1 random_bits_as_u32_post1
    have it : iter2 = it2 0 := by
      cases iter2 with
      | mk u m =>
        simp only at iter2_post1 iter2_post2
        subst u m
        rfl
    rw [it]
    step with inner2 (delta xs 2) k hk _ _ hc (fun j hj => (sample2 w j hj).symm) a ha
    exact ⟨_, rfl, by assumption⟩

theorem process3_spec (xs : Bytes n) (k : Usize) (s : Slice U8) (r : Enum Chunks)
    (a : Data) (hk : k.val < 64) (len : s.val.length = 3)
    (hs : ChunkReads (src xs) (3*k.val) s) (ha : Prefix (delta xs 3) (4*k.val) a) :
    process3 k s r a ⦃ z => ∃ a', z = .cont (r, a') ∧ Prefix (delta xs 3) (4*(k.val+1)) a' ⦄ := by
  unfold process3
  step*
  · rw [first_bits_post1, second_bits_post1, andVal, andVal]
    have h₀ : (random_bits_as_u24.val &&& (2396745#u32).val) ≤ 2396745 := Nat.and_le_right
    have h₁ : (i9.val &&& (2396745#u32).val) ≤ 2396745 := Nat.and_le_right
    scalar_tac
  · rw [i11_post, first_bits_post1, second_bits_post1, third_bits_post1, andVal, andVal, andVal]
    have h₀ : (random_bits_as_u24.val &&& (2396745#u32).val) ≤ 2396745 := Nat.and_le_right
    have h₁ : (i9.val &&& (2396745#u32).val) ≤ 2396745 := Nat.and_le_right
    have h₂ : (i10.val &&& (2396745#u32).val) ≤ 2396745 := Nat.and_le_right
    scalar_tac
  · have hc : coin_toss_outcomes.val = sum3 random_bits_as_u24.val := by
      rw [coin_toss_outcomes_post, i11_post, first_bits_post1, second_bits_post1,
        third_bits_post1, andVal, andVal, andVal, i9_post1, i10_post1]
      rfl
    let b := chunk xs (3*k.val)
    have lt (i) : b i < 256 := UInt8.toNat_lt _
    have x : Joined b 1 i1.val := by
      rw [i1_post, getByte hs 0 (by omega) i i_post]
      exact base b (lt _)
    have y : Joined b 2 i5.val :=
      appendByte (t := i3) (v := i4) x (by decide) (lt 1) (by rw [i3_post]; exact getByte hs 1 (by omega) i2 i2_post)
        i4_post1 i5_post1
    have z : Joined b 3 random_bits_as_u24.val :=
      appendByte (t := i7) (v := i8) y (by decide) (lt 2) (by rw [i7_post]; exact getByte hs 2 (by omega) i6 i6_post)
        i8_post1 random_bits_as_u24_post1
    have it : iter2 = it3 0 := by
      cases iter2 with
      | mk u m =>
        simp only at iter2_post1 iter2_post2
        subst u m
        rfl
    rw [it]
    step with inner3 (delta xs 3) k hk _ _ hc (fun j hj => (sample3 z j hj).symm) a ha
    exact ⟨_, rfl, by assumption⟩

end MLKEM.Equivalence.Libcrux.Binomial
