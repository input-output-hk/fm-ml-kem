import MLKEM.Equivalence.Libcrux.Matrix.MatrixRange

/-! Read pairs of 12-bit candidates in byte order. Each SHAKE128 block
contains exactly 56 triples, so block boundaries preserve the scan. -/

namespace MLKEM.Equivalence.Libcrux.Matrix
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

def one (d : Nat) : List Coeff := if d < q then [↑d] else []

def lo (x y : UInt8) := x.toNat + 256*(y.toNat%16)
def hi (y z : UInt8) := y.toNat/16 + 16*z.toNat

def scan (b : List UInt8) : Nat → List Coeff
  | 0 => []
  | i+1 => scan b i ++ one (lo b[3*i]! b[3*i+1]!) ++ one (hi b[3*i+1]! b[3*i+2]!)

theorem bound (b : List UInt8) (i : Nat) : (scan b i).length ≤ 2*i := by
  have h (x : Nat) : (one x).length ≤ 1 := by unfold one; split <;> simp
  induction i with
  | zero => simp [scan]
  | succ i ih =>
    rw [scan, List.length_append, List.length_append]
    exact (Nat.add_le_add (Nat.add_le_add ih (h _)) (h _)).trans (by omega)

theorem scanAdd (b : List UInt8) (i n : Nat) (hs : 3*(i+n) ≤ b.length) :
    scan b (i+n) = scan b i ++ scan (b.drop (3*i)) n := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    have get (j : Nat) (hj : j < 3*n+3) : (b.drop (3*i))[j]! = b[3*i+j]! := by
      rw [getElem!_pos _ j (by rw [List.length_drop]; omega), List.getElem_drop,
        getElem!_pos b (3*i+j) (by omega)]
    rw [← Nat.add_assoc, scan, ih (by omega), scan.eq_2 (b.drop (3*i)) n]
    rw [get _ (by omega), get _ (by omega), get _ (by omega), Nat.mul_add,
      ← Nat.add_assoc (3*i) (3*n) 1, ← Nat.add_assoc (3*i) (3*n) 2]
    simp only [List.append_assoc]

theorem scanTake (b : List UInt8) (i : Nat) (m : Nat) (hm : 3*i ≤ m) (hl : m ≤ b.length) :
    scan (b.take m) i = scan b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have get (j : Nat) (hj : j < 3*i+3) : (b.take m)[j]! = b[j]! := by
      rw [getElem!_pos _ j (by rw [List.length_take]; omega), List.getElem_take,
        getElem!_pos b j (by omega)]
    rw [scan, scan.eq_2 b i, ih (by omega), get _ (by omega), get _ (by omega), get _ (by omega)]

theorem scanAppend (a b : List UInt8) (i j : Nat) (ha : a.length = 3*i) (hb : b.length = 3*j) :
    scan (a++b) (i+j) = scan a i ++ scan b j := by
  rw [scanAdd _ _ _ (by rw [List.length_append]; omega),
    ← scanTake (a++b) i a.length (by omega) (by simp), List.take_left, ← ha, List.drop_left]

theorem scanBlock (b : Bytes 168) : scan b.toList 56 = Models.Functional.accepted b := by
  suffices ∀ i, i ≤ 56 → scan b.toList i =
      ((List.range i).flatMap fun k =>
        let (x, y) := candidates b (3*k)
        [x, y]).filterMap fun v => if v < q then some (v : Coeff) else none from this 56 (le_refl _)
  intro i hi'
  induction i with
  | zero => rfl
  | succ i ih =>
    have get (j : Nat) (hj : j < 168) : b.toList[j]! = b.getD j 0 := by
      rw [getElem!_pos b.toList j (by simpa using hj), Vector.getElem_toList, Packing.getD _ _ hj]
    rw [scan, ih (by omega), get _ (by omega), get _ (by omega), get _ (by omega), List.range_succ]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.filterMap_append, List.filterMap_cons, List.filterMap_nil, candidates, lo, hi, one]
    split_ifs <;> simp

def values (xs : List Coeff) := xs.map fun x => (x.val : Int)

theorem appendOne (s : Slice I16) (n : Usize) (xs : List Coeff) (d : Nat) (x : I16)
    (h : (s.val.take n.val).map IScalar.val = values xs) (hs : s.val.length = 16)
    (hn : n.val < 16) (hd : d < q) (hx : x.val = ↑d) :
    ((s.set n x).val.take (n.val+1)).map IScalar.val = values (xs ++ one d) := by
  rw [Slice.set_val_eq, List.take_succ_eq_append_getElem (by rw [List.length_set]; omega),
    List.getElem_set_self, List.take_set_of_le (le_refl _), List.map_append, h]
  simp only [one, hd, if_true, values, List.map_append, List.map_cons, List.map_nil, ZMod.val_natCast, Nat.mod_eq_of_lt hd, hx]

theorem decodeBits (x y z : UInt8) :
    let a := x.toBitVec.setWidth 16
    let b := y.toBitVec.setWidth 16
    let c := z.toBitVec.setWidth 16
    (((b &&& 15#16) <<< 8) ||| a).toInt = ↑(lo x y) ∧
    ((c <<< 4) ||| b.sshiftRight 4).toInt = ↑(hi y z) := by
  have mask (t : BitVec 8) : t.setWidth 16 &&& 255#16 = t.setWidth 16 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  have shift (t : BitVec 8) : (t.setWidth 16).sshiftRight 4 &&& 15#16 =
      (t.setWidth 16).sshiftRight 4 := by
    rw [BitVec.sshiftRight_eq_of_msb_false (by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_setWidth]
      have := t.isLt
      omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  have h := unpack x.toBitVec y.toBitVec z.toBitVec
  rw [mask, shift] at h
  simp only [lo, hi, Nat.mul_comm 256, Nat.mul_comm 16]
  exact h

end MLKEM.Equivalence.Libcrux.Matrix
