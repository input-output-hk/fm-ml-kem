import Mathlib.Tactic.IntervalCases
import MLKEM.Equivalence.Libcrux.Codecs.Keys.Pair

/-! Eight unrolled calls to the pair codec make up a portable block.
Offsets count blocks of 24 bytes or 16 lanes. A raw lane fits in 12 bits
and agrees modulo q. A good lane contains the canonical representative. -/

namespace MLKEM.Equivalence.Libcrux.Portable
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Packing
open Models.Libcrux.vector.portable

variable [Params]

def Raw (b : PKVec) (i : Nat) (x : I16) : Prop :=
  0 ≤ x.val ∧ x.val < 4096 ∧ x.val.toNat % q = digit b i

def Good (b : PKVec) (i : Nat) (x : I16) : Prop :=
  x.val = ↑(digit b i)

def Reads (b : PKVec) (off : Nat) (s : Slice U8) : Prop :=
  ∀ j : Nat, j < s.val.length → s.val[j]!.val = input b (off+j)

def Writes (b : PKVec) (off : Nat) (s : List U8) : Prop :=
  ∀ j : Nat, j < s.length → s[j]!.val = output b (off+j)

def Lanes (P : Nat → I16 → Prop) (v : PV) : Prop :=
  ∀ j : Nat, j < 16 → P j v.elements.val[j]!

omit [Params] in
theorem sliceGet {α : Type} [Inhabited α] {xs ys : List α} {i j : Nat}
    (h : ys = xs.slice i j) (hj : j ≤ xs.length) (k : Nat) (hk : i+k < j) :
    ys[k]! = xs[i+k]! := by
  subst ys
  rw [getElem!_pos _ k (by simp [List.slice]; omega), getElem!_pos xs (i+k) (by omega)]
  exact List.getElem_slice i j k xs ⟨hj,hk⟩

theorem decodeBlock (b : PKVec) (o : Nat) (ho : o < 16*kvec)
    (s : Slice U8) (hs : s.val.length = 24) (hr : Reads b (24*o) s) :
    ops.deserialize_12 s ⦃ r => Lanes (fun j => Raw b (16*o+j)) r ⦄ := by
  have pair (i : Nat) (hi : i < 8) (t : Slice U8)
      (ht : t.val = s.val.slice (3*i) (3*i+3)) :
      serialize.deserialize_12_int t ⦃ r =>
        Raw b (16*o+2*i) r.1 ∧ Raw b (16*o+(2*i+1)) r.2 ⦄ := by
    have read (k : Nat) (hk : k < 3) : t.val[k]!.val = input b (3*(8*o+i)+k) := by
      rw [sliceGet ht (by omega) k (by omega), hr _ (by omega)]
      congr 1
      omega
    step with decode t (by rw [ht]; simp [List.slice]; omega) as ⟨r, ha, hb⟩
    rw [read 0 (by decide), read 1 (by decide)] at ha
    rw [read 1 (by decide), read 2 (by decide)] at hb
    have h := readPair b (8*o+i) (by omega)
    rw [show 2*(8*o+i) = 16*o+2*i by omega, Nat.add_assoc (16*o) (2*i) 1] at h
    have h0 := input_lt b (3*(8*o+i))
    have h1 := input_lt b (3*(8*o+i)+1)
    have h2 := input_lt b (3*(8*o+i)+2)
    simp only [Raw, ha, hb, Int.toNat_natCast, Nat.add_zero, h.1, h.2]
    exact ⟨⟨by omega, by omega, trivial⟩, by omega, by omega, trivial⟩
  change vector.portable.deserialize_12 s ⦃ r => Lanes _ r ⦄
  simp only [vector.portable.deserialize_12,
    SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
  unfold serialize.deserialize_12
  step as ⟨t0, ht0, _⟩
  step with pair 0 (by decide) t0 ht0
  step as ⟨t1, ht1, _⟩
  step with pair 1 (by decide) t1 ht1
  step as ⟨t2, ht2, _⟩
  step with pair 2 (by decide) t2 ht2
  step as ⟨t3, ht3, _⟩
  step with pair 3 (by decide) t3 ht3
  step as ⟨t4, ht4, _⟩
  step with pair 4 (by decide) t4 ht4
  step as ⟨t5, ht5, _⟩
  step with pair 5 (by decide) t5 ht5
  step as ⟨t6, ht6, _⟩
  step with pair 6 (by decide) t6 ht6
  step as ⟨t7, ht7, _⟩
  step with pair 7 (by decide) t7 ht7
  simp only [Aeneas.Std.uncurry, spec_ok, Lanes, Array.make_val]
  intro j hj
  interval_cases j <;> assumption

theorem encodeBlock (b : PKVec) (o : Nat) (ho : o < 16*kvec)
    (v : PV) (hv : Lanes (fun j => Good b (16*o+j)) v) :
    ops.serialize_12 v ⦃ r => Writes b (24*o) r.val ⦄ := by
  have len : v.elements.val.length = 16 := by rw [v.elements.property]; scalar_tac
  have pair (i : Nat) (hi : i < 8) (t : Slice I16)
      (ht : t.val = v.elements.to_slice.val.slice (2*i) (2*i+2)) :
      serialize.serialize_12_int t ⦃ r =>
        r.1.val = output b (24*o+3*i) ∧ r.2.1.val = output b (24*o+(3*i+1)) ∧
        r.2.2.val = output b (24*o+(3*i+2)) ⦄ := by
    rw [Array.val_to_slice] at ht
    have read (k : Nat) (hk : k < 2) : t.val[k]!.val = ↑(digit b (2*(8*o+i)+k)) := by
      rw [sliceGet ht (by omega) k (by omega), show 2*(8*o+i)+k = 16*o+(2*i+k) by omega]
      exact hv _ (by omega)
    have h₀ := read 0 (by decide)
    have h₁ := read 1 (by decide)
    have l₀ := digit_lt b (i := 2*(8*o+i)+0) (by omega)
    have l₁ := digit_lt b (i := 2*(8*o+i)+1) (by omega)
    step with encode t (by rw [ht]; simp [List.slice]; omega) (by omega) (by omega) as ⟨r, ha, hb, hc⟩
    rw [ha, hb, hc, h₀, h₁, Int.toNat_natCast, Int.toNat_natCast, Nat.add_zero]
    have h := writePair b (8*o+i) (by omega)
    rw [show 3*(8*o+i) = 24*o+3*i by omega, Nat.add_assoc (24*o) (3*i) 1,
      Nat.add_assoc (24*o) (3*i) 2] at h
    exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
  change vector.portable.serialize_12 v ⦃ r => Writes b (24*o) r.val ⦄
  unfold vector.portable.serialize_12 serialize.serialize_12
  step as ⟨t0, ht0, _⟩
  step with pair 0 (by decide) t0 ht0
  step as ⟨t1, ht1, _⟩
  step with pair 1 (by decide) t1 ht1
  step as ⟨t2, ht2, _⟩
  step with pair 2 (by decide) t2 ht2
  step as ⟨t3, ht3, _⟩
  step with pair 3 (by decide) t3 ht3
  step as ⟨t4, ht4, _⟩
  step with pair 4 (by decide) t4 ht4
  step as ⟨t5, ht5, _⟩
  step with pair 5 (by decide) t5 ht5
  step as ⟨t6, ht6, _⟩
  step with pair 6 (by decide) t6 ht6
  step as ⟨t7, ht7, _⟩
  step with pair 7 (by decide) t7 ht7
  simp only [Aeneas.Std.uncurry, bind_ok, spec_ok, Array.make_val,
    Array.Insts.Libcrux_secretsTraitsDeclassifyArray.declassify]
  intro j hj
  change j < 24 at hj
  interval_cases j <;> assumption

end MLKEM.Equivalence.Libcrux.Portable
