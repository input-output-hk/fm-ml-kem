import Zswap.Equivalence.Libcrux.Codecs.Ciphertext.Layout4
import Zswap.Equivalence.Libcrux.Codecs.Ciphertext.Layout5
import Zswap.Equivalence.Libcrux.Codecs.Ciphertext.Layout10
import Zswap.Equivalence.Libcrux.Codecs.Ciphertext.Layout11

/-! Move the bit window to a new slice without changing its contents. -/

namespace Zswap.Equivalence.Libcrux.Layout
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing

theorem offset (w : Nat) (hw : 0 < w) (n i j : Nat) (f : Nat → Nat) :
    bits w n (w*i+j) f = bits w n j (fun k => f (i+k)) := by
  simp only [bits,Nat.add_assoc,Nat.mul_add_div hw,Nat.mul_add_mod]

theorem laneEq (w : Nat) (hw : w ≤ 11) (k : Nat) (hk : k < 2^w) :
    (lane w k).val = (k : Int) := by
  have sm : 2^w ≤ 2048 := Nat.pow_le_pow_right (by decide) hw
  change ((BitVec.ofNat w k).setWidth 16).toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt] <;> simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hk] <;> omega

theorem asLane (w : Nat) (hw : w ≤ 11) (k : Nat) (hk : k < 2^w)
    (x : I16) (e : x.val = (k : Int)) : x = lane w k := by
  rw [IScalar.eq_equiv, e, laneEq _ hw _ hk]

theorem subSlice {α : Type} [Inhabited α] (f : Nat → α)
    {xs ys : List α} (pos n : Nat) (h : ys = xs.slice pos (pos+n))
    (le : pos+n ≤ xs.length) (hx : ∀ i < xs.length, xs[i]! = f i) :
    ys.length = n ∧ ∀ i < n, ys[i]! = f (pos+i) := by
  refine ⟨by rw [h]; simp [List.slice]; omega,?_⟩
  intro i hi
  rw [sliceGet h le _ (by omega),hx _ (by omega)]

def Read (w : Nat) (fn : Slice U8 → Result PV) : Prop :=
  ∀ (s : Slice U8) (f : Nat → Nat), s.val.length = 2*w →
    (∀ i < s.val.length, s.val[i]! = octet (f i)) →
    fn s ⦃ r => Quantize.Digits (fun i => bits 8 w (w*i) f) r ⦄

def Write (w : Nat) {size : Usize} (fn : PV → Result (Aeneas.Std.Array U8 size)) : Prop :=
  ∀ (v : PV) (f : Nat → Nat), Quantize.Digits f v → (∀ i < 16, f i < 2^w) →
    fn v ⦃ r => ∀ j < 2*w, r.val[j]! = octet (bits w 8 (8*j) f) ⦄

end Zswap.Equivalence.Libcrux.Layout
