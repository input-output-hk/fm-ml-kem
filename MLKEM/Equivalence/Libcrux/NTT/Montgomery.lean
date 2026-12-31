import MLKEM.Equivalence.Libcrux.NTT.Barrett

/-! Montgomery reduction for products of signed 16-bit integers. The
subtracted multiple of q agrees in all 16 low bits, so subtraction of
the two shifted high halves implements exact division by 65536. -/

namespace MLKEM.Equivalence.Libcrux.Reduction
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Models.Libcrux.vector.portable

def factor (x : Int) := (x.bmod 65536 * 62209).bmod 65536

theorem divisible (x : Int) : (factor x * 3329) % 65536 = x % 65536 := by
  have e : factor x % 65536 = (x.bmod 65536 * 62209) % 65536 := Int.bmod_emod
  have b : x.bmod 65536 % 65536 = x % 65536 := Int.bmod_emod
  omega

theorem factorRange (x : Int) : -32768 ≤ factor x ∧ factor x < 32768 := by
  unfold factor
  rw [Int.bmod_eq_emod]
  split <;> omega

theorem reduction (x : Int) (lo : -1073741824 ≤ x) (hi : x ≤ 1073741824) :
    let r := x / 65536 - factor x * 3329 / 65536
    r * 65536 = x - factor x * 3329 ∧ -18049 ≤ r ∧ r ≤ 18049 := by
  have e := divisible x
  have bound := factorRange x
  dsimp only
  omega

theorem montgomery (x : I32) (lo : -1073741824 ≤ x.val) (hi : x.val ≤ 1073741824) :
    arithmetic.montgomery_reduce_element x ⦃ r =>
      r.val * 65536 = x.val - factor x.val * 3329 ∧ -18049 ≤ r.val ∧ r.val ≤ 18049 ⦄ := by
  unfold arithmetic.montgomery_reduce_element arithmetic.MONTGOMERY_SHIFT
    vector.traits.FIELD_MODULUS vector.traits.INVERSE_OF_MODULUS_MOD_MONTGOMERY_R
  step with truncate x as ⟨i, hi'⟩
  step with widen i as ⟨j, hj⟩
  have cast : Models.Libcrux.U32.Insts.Libcrux_secretsIntCastOps.as_i32 62209#u32 = .ok 62209#i32 := by
    simp only [Models.Libcrux.U32.Insts.Libcrux_secretsIntCastOps.as_i32,
      libcrux_secrets.traits.Declassify.Blanket.declassify,
      libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok]
    rfl
  simp only [libcrux_secrets.traits.Classify.Blanket.classify, bind_ok, cast]
  step as ⟨prod, hp⟩
  step with truncate prod as ⟨a, ha⟩
  step with widen a as ⟨b, hb⟩
  step with widen 3329#i16 as ⟨q', hq⟩
  have he : b.val = factor x.val := by rw [hb, ha, hp, hj, hi']; rfl
  change q'.val = 3329 at hq
  step as ⟨mul, hm⟩
  step as ⟨t, ht, _⟩
  rw [Int.shiftRight_eq_div_pow, hm, hq] at ht
  step with narrow t (by scalar_tac) (by scalar_tac) as ⟨c, hc⟩
  step as ⟨u, hu, _⟩
  rw [Int.shiftRight_eq_div_pow] at hu
  step with narrow u (by omega) (by omega) as ⟨v, hv⟩
  have bounds := reduction x.val lo hi
  rw [he] at ht
  step as ⟨r, hr⟩
  rw [hr, hv, hu, hc, ht]
  exact bounds

theorem scale (x r : Int) (h : r*65536 = x - factor x*3329) :
    (r : Coeff) * 65536 = (x : Coeff) := by
  have e := congrArg (fun z : Int => (z : Coeff)) h
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat, show (3329 : Coeff) = 0 by decide,
    mul_zero, sub_zero] at e
  exact e

theorem product (a b : I16) (n : Int) (blo : -n ≤ b.val) (bhi : b.val ≤ n) :
    -(32768*n) ≤ a.val*b.val ∧ a.val*b.val ≤ 32768*n := by
  have bounds : -32768 ≤ a.val ∧ a.val ≤ 32768 := by scalar_tac
  have lo : 0 ≤ a.val+32768 := by omega
  have hi : 0 ≤ 32768-a.val := by omega
  have pos : 0 ≤ b.val+n := by omega
  have neg : 0 ≤ n-b.val := by omega
  constructor
  · nlinarith [mul_nonneg lo pos, mul_nonneg hi neg]
  · nlinarith [mul_nonneg lo neg, mul_nonneg hi pos]

theorem multiply (a b : I16) :
    arithmetic.montgomery_multiply_fe_by_fer a b ⦃ r =>
      r.val * 65536 = a.val*b.val - factor (a.val*b.val) * 3329 ∧
      (r.val : Coeff) * 65536 = (a.val : Coeff) * (b.val : Coeff) ⦄ := by
  have ⟨lo, hi⟩ := product a b 32768 (by scalar_tac) (by scalar_tac)
  unfold arithmetic.montgomery_multiply_fe_by_fer
  step with widen a as ⟨x, hx⟩
  step with widen b as ⟨y, hy⟩
  step as ⟨z, hz⟩
  rw [hx, hy] at hz
  step with montgomery z (by omega) (by omega) as ⟨r, hr, _, _⟩
  rw [hz] at hr
  exact ⟨hr, by rw [← Int.cast_mul]; exact scale _ _ hr⟩

theorem twiddle (a b : I16) (lo : -3328 ≤ b.val) (hi : b.val ≤ 3328)
    (z : Coeff) (hz : (b.val : Coeff) = z * 65536) :
    arithmetic.montgomery_multiply_fe_by_fer a b ⦃ r =>
      -3328 ≤ r.val ∧ r.val ≤ 3328 ∧ (r.val : Coeff) = (a.val : Coeff) * z ⦄ := by
  apply spec_mono (multiply a b)
  rintro r ⟨eq, val⟩
  have hp := product a b 3328 lo hi
  have hf := factorRange (a.val*b.val)
  refine ⟨by omega, by omega, ?_⟩
  rw [hz, ← mul_assoc] at val
  have e := congrArg (fun x : Coeff => x * 169) val
  simpa only [mul_assoc, show (65536 : Coeff) * 169 = 1 by decide, mul_one] using e

end MLKEM.Equivalence.Libcrux.Reduction
