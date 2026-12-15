import Zswap.Equivalence.Libcrux.Noise.NoiseVector

/-! Each mask keeps one bit per field. The lower fields cannot carry
into the requested field when adding the two or three masked words. -/

namespace Zswap.Equivalence.Libcrux.Binomial
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

def bit (w i : Nat) := (w >>> i) % 2

def sum2 (w : Nat) := (w &&& 1431655765) + ((w >>> 1) &&& 1431655765)
def sum3 (w : Nat) :=
  (w &&& 2396745) + ((w >>> 1) &&& 2396745) + ((w >>> 2) &&& 2396745)

theorem low (w m i : Nat) : (w &&& m) % 2^i ≤ m % 2^i := by
  rw [Nat.and_mod_two_pow]
  exact Nat.and_le_right

theorem single (w m n i j : Nat) (h : (m >>> i) % 2^n = 1) :
    (((w >>> j) &&& m) / 2^i) % 2^n = bit w (i+j) := by
  rw [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib, Nat.and_mod_two_pow, h,
    Nat.and_one_is_mod, ← Nat.shiftRight_add, Nat.add_comm j]
  unfold bit
  exact Nat.mod_mod_of_dvd _ (dvd_pow_self _ (by
    intro e
    simp [e] at h; omega))

theorem count2 (w i : Nat) (hi : i < 32) (even : i % 2 = 0) :
    (sum2 w >>> i) % 4 = bit w i + bit w (i+1) := by
  have layout : 2*(1431655765 % 2^i) < 2^i ∧ (1431655765 >>> i) % 2^2 = 1 := by
    interval_cases i <;> first | decide | omega
  have carry := low w 1431655765 i
  have carry' := low (w >>> 1) 1431655765 i
  have p := single w _ _ _ 0 layout.2
  have r := single w _ _ _ 1 layout.2
  simp only [Nat.shiftRight_zero, Nat.add_zero] at p
  simp only [Nat.reducePow] at p r
  rw [sum2, Nat.shiftRight_eq_div_pow, Nat.add_div (by positivity), if_neg (by omega),
    Nat.add_zero, Nat.add_mod, p, r]
  unfold bit
  omega

theorem count3 (w i : Nat) (hi : i < 24) (trip : i % 3 = 0) :
    (sum3 w >>> i) % 8 = bit w i + bit w (i+1) + bit w (i+2) := by
  have layout : 3*(2396745 % 2^i) < 2^i ∧ (2396745 >>> i) % 2^3 = 1 := by
    interval_cases i <;> first | decide | omega
  have a := low w 2396745 i
  have b := low (w >>> 1) 2396745 i
  have c := low (w >>> 2) 2396745 i
  have p := single w _ _ _ 0 layout.2
  have r := single w _ _ _ 1 layout.2
  have s := single w _ _ _ 2 layout.2
  simp only [Nat.shiftRight_zero, Nat.add_zero] at p
  simp only [Nat.reducePow] at p r s
  rw [sum3, Nat.shiftRight_eq_div_pow, Nat.add_div (by positivity), if_neg (by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : _ + _ < 2^i)]; omega),
    Nat.add_zero, Nat.add_div (by positivity), if_neg (by omega), Nat.add_zero]
  rw [Nat.add_mod, s]
  conv => lhs; lhs; lhs; rw [Nat.add_mod, p, r]
  unfold bit
  omega

def Joined (b : Nat → Nat) (n w : Nat) :=
  w < 2^(8*n) ∧ ∀ i < 8*n, bit w i = bit (b (i/8)) (i%8)

theorem base (b : Nat → Nat) (h : b 0 < 256) : Joined b 1 (b 0) := by
  refine ⟨h, ?_⟩
  intro i hi
  rw [Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi]

theorem more {b : Nat → Nat} {n w : Nat} (h : Joined b n w) (lt : b n < 256) :
    Joined b (n+1) (w ||| b n <<< (8*n)) := by
  rw [Joined, Nat.mul_succ]
  refine ⟨Nat.or_lt_two_pow (h.1.trans_le (Nat.pow_le_pow_right (by decide) (by omega))) ?_, ?_⟩
  · rw [Nat.add_comm]
    exact Nat.shiftLeft_lt (n := 8) lt
  intro i hi
  have eq (a x c y : Nat) (e : a.testBit x = c.testBit y) : bit a x = bit c y := by
    simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_decide] at e
    unfold bit
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    omega
  by_cases lo : i < 8*n
  · rw [← h.2 i lo]
    apply eq
    simp [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.not_le.mpr lo]
  · have zero := Nat.testBit_eq_false_of_lt
      (h.1.trans_le (Nat.pow_le_pow_right (by decide) (show 8*n ≤ i by omega)))
    apply eq
    rw [Nat.testBit_or, Nat.testBit_shiftLeft, zero, show i/8 = n by omega,
      show i%8 = i - 8*n by omega]
    simp [show i ≥ 8*n by omega]

def diff2 (w i : Nat) : Int :=
  ↑((sum2 w >>> (4*i)) % 4) - ↑((sum2 w >>> (4*i+2)) % 4)

def diff3 (w i : Nat) : Int :=
  ↑((sum3 w >>> (6*i)) % 8) - ↑((sum3 w >>> (6*i+3)) % 8)

def inputBit {n : Nat} (xs : Bytes n) (i : Nat) :=
  (xs.getD (i/8) 0).toNat / 2^(i%8) % 2

def count {n : Nat} (xs : Bytes n) (eta i : Nat) :=
  ((List.range eta).map fun j => inputBit xs (i+j)).sum

def delta {n : Nat} (xs : Bytes n) (eta i : Nat) : Int :=
  ↑(count xs eta (2*i*eta)) - ↑(count xs eta (2*i*eta + eta))

def chunk {n : Nat} (xs : Bytes n) (off j : Nat) := (xs.getD (off+j) 0).toNat

theorem readBit {n off w size : Nat} {xs : Bytes n} (h : Joined (chunk xs off) size w)
    (i : Nat) (hi : i < 8*size) : bit w i = inputBit xs (8*off+i) := by
  rw [h.2 _ hi, inputBit, bit, chunk, Nat.shiftRight_eq_div_pow,
    show (8*off+i)/8 = off+i/8 by omega, show (8*off+i)%8 = i%8 by omega]

theorem sample2 {n k w : Nat} {xs : Bytes n} (h : Joined (chunk xs (4*k)) 4 w)
    (j : Nat) (hj : j < 8) : diff2 w j = delta xs 2 (8*k+j) := by
  rw [diff2, count2 _ _ (by omega) (by omega), count2 _ _ (by omega) (by omega)]
  simp (disch := omega) only [readBit h, delta, count, show List.range 2 = [0,1] by decide,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [show 2*(8*k+j)*2 = 8*(4*k)+4*j by omega]
  simp only [Nat.add_assoc]

theorem sample3 {n k w : Nat} {xs : Bytes n} (h : Joined (chunk xs (3*k)) 3 w)
    (j : Nat) (hj : j < 4) : diff3 w j = delta xs 3 (4*k+j) := by
  rw [diff3, count3 _ _ (by omega) (by omega), count3 _ _ (by omega) (by omega)]
  simp (disch := omega) only [readBit h, delta, count, show List.range 3 = [0,1,2] by decide,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, ← Nat.add_assoc]
  rw [show 2*(4*k+j)*3 = 8*(3*k)+6*j by omega]

theorem countBound {n : Nat} (xs : Bytes n) (eta i : Nat) : count xs eta i ≤ eta := by
  induction eta with
  | zero => simp [count]
  | succ e ih =>
    rw [count, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    unfold count at ih
    unfold inputBit at *
    omega

theorem deltaBound {n : Nat} (xs : Bytes n) (eta i : Nat) :
    -(eta : Int) ≤ delta xs eta i ∧ delta xs eta i ≤ (eta : Int) := by
  have := countBound xs eta (2*i*eta)
  have := countBound xs eta (2*i*eta + eta)
  unfold delta
  omega

theorem coeff {eta : Nat} (xs : Bytes (64*eta)) (i : Nat) (hi : i < 256) :
    (delta xs eta i : Coeff) = (samplePolyCBD eta xs)[i] := by
  rw [delta, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, samplePolyCBD, Vector.getElem_ofFn]
  rfl

end Zswap.Equivalence.Libcrux.Binomial
