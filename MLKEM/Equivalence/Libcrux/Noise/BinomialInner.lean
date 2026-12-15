import MLKEM.Equivalence.Libcrux.Noise.BinomialIter

/-! Each group of masked counts yields one signed difference. Both
stepped loops extend a prefix of correct coefficients in the scratch array. -/

namespace MLKEM.Equivalence.Libcrux.Binomial
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

def Prefix (f : Nat → Int) (n : Nat) (a : Data) :=
  Filled (fun i x => x.val = f i) n a.val

theorem smallCast (x : U32) (hx : x.val < 8) :
    (UScalar.hcast .I16 x).val = (x.val : Int) := by
  change (x.bv.setWidth 16).toInt = (x.bv.toNat : Int)
  change x.bv.toNat < 8 at hx
  rw [BitVec.toInt_eq_toNat_of_lt, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_setWidth]; omega

theorem mask2 (x y : U32) (h : y.val = (x &&& 3#u32).val) :
    (UScalar.hcast .I16 y).val = ↑(x.val % 4) := by
  have he : y.val = x.val % 4 := by
    rw [h]
    change (x.bv &&& 3#32).toNat = x.bv.toNat % 4
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 2
  rw [smallCast _ (by omega), he]

theorem off2 (x : U32) (hx : x.val < 8) :
    (UScalar.cast .Usize x).val = x.val := by
  change (x.bv.setWidth UScalarTy.Usize.numBits).toNat = x.bv.toNat
  change x.bv.toNat < 8 at hx
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt]
  change _ < 2 ^ System.Platform.numBits
  rcases System.Platform.numBits_eq with h|h <;> rw [h] <;> omega

theorem step2 (f : Nat → Int) (k : Usize) (hk : k.val < 32)
    (w : Nat) (c : U32) (hc : c.val = sum2 w)
    (j : Nat) (hj : j < 8) (eq : f (8*k.val+j) = diff2 w j)
    (a : Data) (ha : Prefix f (8*k.val+j) a) :
    sampling.sample_from_binomial_distribution_2_loop0_loop0.body k c (it2 j) a
      ⦃ r => ∃ a', r = .cont (it2 (j+1), a') ∧ Prefix f (8*k.val+j+1) a' ⦄ := by
  have hn := next2 j hj
  have hi := idxVal j hj.le
  unfold sampling.sample_from_binomial_distribution_2_loop0_loop0.body
  rw [hn, bind_tc_ok]
  step as ⟨i, i_post1, _⟩
  step
  step
  step
  step
  step
  step
  step
  step
  have e1 := (congrArg IScalar.val outcome_1_post).trans (mask2 i i1 i1_post1)
  have e2 := (congrArg IScalar.val outcome_2_post).trans (mask2 i3 i4 i4_post1)
  have off : offset.val = j := by
    rw [hi, Nat.shiftRight_eq_div_pow] at i5_post1
    rw [offset_post, off2 _ (by omega)]
    omega
  step*
  subst a
  refine ⟨_, rfl, ?_⟩
  unfold Prefix
  rw [Array.set_val_eq]
  apply fill ha (by omega)
  rw [eq, diff2, i6_post, e1, e2, i3_post1, i_post1, hc, i2_post, hi]

theorem mask3 (x y : U32) (h : y.val = (x &&& 7#u32).val) :
    (UScalar.hcast .I16 y).val = ↑(x.val % 8) := by
  have he : y.val = x.val % 8 := by
    rw [h]
    change (x.bv &&& 7#32).toNat = x.bv.toNat % 8
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 3
  rw [smallCast _ (by omega), he]

theorem off3 (x : I32) (hx : 0 ≤ x.val) (hu : x.val < 4) :
    (IScalar.hcast .Usize x).val = x.val.toNat := by
  change (x.bv.signExtend UScalarTy.Usize.numBits).toNat = x.bv.toInt.toNat
  change 0 ≤ x.bv.toInt at hx
  change x.bv.toInt < 4 at hu
  have sign : x.bv.msb = false := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt]
    unfold BitVec.toInt at hx
    have := x.bv.isLt
    change x.bv.toNat < 2 ^ 32 at this
    change 2*x.bv.toNat < 2 ^ 32
    omega
  rw [BitVec.toNat_signExtend, sign, BitVec.toNat_setWidth]
  have lt : x.bv.toNat < 2^31 := by
    rw [BitVec.msb_eq_false_iff_two_mul_lt] at sign
    change 2*x.bv.toNat < 2 ^ 32 at sign
    omega
  rw [BitVec.toInt_eq_toNat_of_lt (by omega), Nat.mod_eq_of_lt]
  · simp
  · change _ < 2 ^ System.Platform.numBits
    rcases System.Platform.numBits_eq with h|h <;> rw [h] <;> omega

theorem step3 (f : Nat → Int) (k : Usize) (hk : k.val < 64)
    (w : Nat) (c : U32) (hc : c.val = sum3 w)
    (j : Nat) (hj : j < 4) (eq : f (4*k.val+j) = diff3 w j)
    (a : Data) (ha : Prefix f (4*k.val+j) a) :
    sampling.sample_from_binomial_distribution_3_loop0_loop0.body k c (it3 j) a
      ⦃ r => ∃ a', r = .cont (it3 (j+1), a') ∧ Prefix f (4*k.val+j+1) a' ⦄ := by
  have hn := next3 j hj
  have hi : (idx3 j).val = ↑(6*j) := posVal _ (by omega)
  unfold sampling.sample_from_binomial_distribution_3_loop0_loop0.body
  rw [hn, bind_tc_ok]
  step as ⟨i, i_post1, _⟩
  step
  step
  step
  step
  step
  step
  step
  step
  have e1 := (congrArg IScalar.val outcome_1_post).trans (mask3 i i1 i1_post1)
  have e2 := (congrArg IScalar.val outcome_2_post).trans (mask3 i3 i4 i4_post1)
  have div : i5.val = (j : Int) := by
    rw [i5_post, hi]
    interval_cases j <;> decide
  have off : offset.val = j := by
    rw [offset_post, off3 _ (by omega) (by omega), div, Int.toNat_natCast]
  step*
  subst a
  refine ⟨_, rfl, ?_⟩
  unfold Prefix
  rw [Array.set_val_eq]
  apply fill ha (by omega)
  rw [eq, diff3, i6_post, e1, e2, i3_post1, i_post1, hc, i2_post, hi]
  rw [Int.toNat_natCast, show ((↑(6*j) : Int)+3).toNat = 6*j+3 by omega]

theorem run {I : Type} (body : I → Data → Result (ControlFlow (I × Data) Data))
    (base size : Nat) (it : Nat → I) (f : Nat → Int)
    (advance : ∀ j < size, ∀ v, Prefix f (base+j) v →
      body (it j) v ⦃ r => ∃ a', r = .cont (it (j+1), a') ∧ Prefix f (base+j+1) a' ⦄)
    (stop : ∀ v, body (it size) v = .ok (.done v)) (a : Data) (ha : Prefix f base a) :
    loop (fun (u, x) => body u x) (it 0, a) ⦃ r => Prefix f (base+size) r ⦄ := by
  suffices ∀ (n j : Nat), n+j = size → ∀ v : Data, Prefix f (base+j) v →
      loop (fun (u, x) => body u x) (it j, v) ⦃ r => Prefix f (base+size) r ⦄ from
    this size 0 rfl a ha
  intro n
  induction n with
  | zero =>
    intro j h v hv
    have e : j = size := by omega
    subst j
    rw [loop.eq_1]
    simp only [stop, spec_ok]
    exact hv
  | succ n ih =>
    intro j h v hv
    obtain ⟨_, ret, b, rfl, hb⟩ := spec_imp_exists (advance j (by omega) v hv)
    rw [loop.eq_1]
    simp only [ret]
    apply ih (j+1) (by omega) b
    rwa [← Nat.add_assoc]

theorem inner2 (f : Nat → Int) (k : Usize) (hk : k.val < 32)
    (w : Nat) (c : U32) (hc : c.val = sum2 w)
    (eq : ∀ j < 8, f (8*k.val+j) = diff2 w j)
    (a : Data) (ha : Prefix f (8*k.val) a) :
    sampling.sample_from_binomial_distribution_2_loop0_loop0 (it2 0) a k c
      ⦃ r => Prefix f (8*(k.val+1)) r ⦄ := by
  rw [Nat.mul_add, Nat.mul_one]
  exact run (sampling.sample_from_binomial_distribution_2_loop0_loop0.body k c) (8*k.val)
    8 it2 f (advance := fun j hj => step2 f k hk w c hc j hj (eq j hj))
    (stop := by
      intro v
      unfold sampling.sample_from_binomial_distribution_2_loop0_loop0.body
      rw [done2, bind_tc_ok]
      rfl) a ha

theorem inner3 (f : Nat → Int) (k : Usize) (hk : k.val < 64)
    (w : Nat) (c : U32) (hc : c.val = sum3 w)
    (eq : ∀ j < 4, f (4*k.val+j) = diff3 w j)
    (a : Data) (ha : Prefix f (4*k.val) a) :
    sampling.sample_from_binomial_distribution_3_loop0_loop0 (it3 0) a k c
      ⦃ r => Prefix f (4*(k.val+1)) r ⦄ := by
  rw [Nat.mul_add, Nat.mul_one]
  exact run (sampling.sample_from_binomial_distribution_3_loop0_loop0.body k c) (4*k.val)
    4 it3 f (advance := fun j hj => step3 f k hk w c hc j hj (eq j hj))
    (stop := by
      intro v
      unfold sampling.sample_from_binomial_distribution_3_loop0_loop0.body
      rw [done3, bind_tc_ok]
      rfl) a ha

end MLKEM.Equivalence.Libcrux.Binomial
