import MLKEM.Equivalence.Libcrux.NTT.Inverse.InverseBlocks

/-! The inverse passes over the vectors consume twiddles in descending order. -/

namespace MLKEM.Equivalence.Libcrux.Inverse
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Transform (Twiddle root zeta Block Bounded values row)

variable {f g : Poly}

theorem layer3 (h : Layer 16 8 f g)
    (z : Usize) (hz : z.val = 32) (x : RE) (hx : Binomial.Centered 8800 f x) :
    invert_ntt.invert_ntt_at_layer_3 ops z x
      ⦃ r => r.1.val = 16 ∧ Binomial.Centered 8800 g r.2 ⦄ := by
  let inv := fun k (p : Usize × RE) => p.1.val = 32-1*k ∧ Product.Progress 8800 8800 f g k p.2.coefficients
  unfold invert_ntt.invert_ntt_at_layer_3 invert_ntt.invert_ntt_at_layer_3_loop
  refine Matrix.forRange 16#usize _ inv _ _ ⟨by simpa using hz, Product.initial hx⟩ ?_ ?_
  · rintro r ⟨t, y⟩ _ _ hn ⟨ht, hy⟩
    simp only [invert_ntt.invert_ntt_at_layer_3_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ht, Product.finish hy⟩
  · rintro r r' ⟨t, y⟩ lt _ hn ⟨ht, hy⟩
    change r.start.val < 16 at lt
    change t.val = 32-1*r.start.val at ht
    simp only [invert_ntt.invert_ntt_at_layer_3_loop.body, hn, bind_ok]
    have : 1 ≤ t.val := by omega
    step as ⟨i0, hi0⟩
    step as ⟨v, hv⟩
    have cur := hy r.start.val lt
    rw [if_neg (by omega)] at cur
    have cur' : Block 8800 (values f r.start.val) v := by rw [hv]; exact cur
    step with zeta i0 (by omega) as ⟨c0, hc0⟩
    rw [show i0.val = 31-(1*r.start.val+0) by omega] at hc0
    step with inner3 h lt cur' hc0 as ⟨w, hw⟩
    step as ⟨a, ha⟩
    subst a
    refine ⟨_, rfl, ?_, Product.advance hy hw⟩
    dsimp only
    omega

theorem layer2 (h : Layer 32 4 f g)
    (z : Usize) (hz : z.val = 64) (x : RE) (hx : Binomial.Centered 8800 f x) :
    invert_ntt.invert_ntt_at_layer_2 ops z x
      ⦃ r => r.1.val = 32 ∧ Binomial.Centered 8800 g r.2 ⦄ := by
  let inv := fun k (p : Usize × RE) => p.1.val = 64-2*k ∧ Product.Progress 8800 8800 f g k p.2.coefficients
  unfold invert_ntt.invert_ntt_at_layer_2 invert_ntt.invert_ntt_at_layer_2_loop
  refine Matrix.forRange 16#usize _ inv _ _ ⟨by simpa using hz, Product.initial hx⟩ ?_ ?_
  · rintro r ⟨t, y⟩ _ _ hn ⟨ht, hy⟩
    simp only [invert_ntt.invert_ntt_at_layer_2_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ht, Product.finish hy⟩
  · rintro r r' ⟨t, y⟩ lt _ hn ⟨ht, hy⟩
    change r.start.val < 16 at lt
    change t.val = 64-2*r.start.val at ht
    simp only [invert_ntt.invert_ntt_at_layer_2_loop.body, hn, bind_ok]
    have : 1 ≤ t.val := by omega
    step as ⟨i0, hi0⟩
    step as ⟨v, hv⟩
    have cur := hy r.start.val lt
    rw [if_neg (by omega)] at cur
    have cur' : Block 8800 (values f r.start.val) v := by rw [hv]; exact cur
    step with zeta i0 (by omega) as ⟨c0, hc0⟩
    rw [show i0.val = 63-(2*r.start.val+0) by omega] at hc0
    have : 1 ≤ i0.val := by omega
    step as ⟨i1, hi1⟩
    step with zeta i1 (by omega) as ⟨c1, hc1⟩
    rw [show i1.val = 63-(2*r.start.val+1) by omega] at hc1
    step with inner2 h lt cur' hc0 hc1 as ⟨w, hw⟩
    step as ⟨a, ha⟩
    subst a
    refine ⟨_, rfl, ?_, Product.advance hy hw⟩
    dsimp only
    omega

theorem layer1 (h : Layer 64 2 f g)
    (z : Usize) (hz : z.val = 128) (x : RE) (hx : Binomial.Centered 8800 f x) :
    invert_ntt.invert_ntt_at_layer_1 ops z x
      ⦃ r => r.1.val = 64 ∧ Binomial.Centered 8800 g r.2 ⦄ := by
  let inv := fun k (p : Usize × RE) => p.1.val = 128-4*k ∧ Product.Progress 8800 8800 f g k p.2.coefficients
  unfold invert_ntt.invert_ntt_at_layer_1 invert_ntt.invert_ntt_at_layer_1_loop
  refine Matrix.forRange 16#usize _ inv _ _ ⟨by simpa using hz, Product.initial hx⟩ ?_ ?_
  · rintro r ⟨t, y⟩ _ _ hn ⟨ht, hy⟩
    simp only [invert_ntt.invert_ntt_at_layer_1_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ht, Product.finish hy⟩
  · rintro r r' ⟨t, y⟩ lt _ hn ⟨ht, hy⟩
    change r.start.val < 16 at lt
    change t.val = 128-4*r.start.val at ht
    simp only [invert_ntt.invert_ntt_at_layer_1_loop.body, hn, bind_ok]
    have : 1 ≤ t.val := by omega
    step as ⟨i0, hi0⟩
    step as ⟨v, hv⟩
    have cur := hy r.start.val lt
    rw [if_neg (by omega)] at cur
    have cur' : Block 8800 (values f r.start.val) v := by rw [hv]; exact cur
    step with zeta i0 (by omega) as ⟨c0, hc0⟩
    rw [show i0.val = 127-(4*r.start.val+0) by omega] at hc0
    have : 1 ≤ i0.val := by omega
    step as ⟨i1, hi1⟩
    step with zeta i1 (by omega) as ⟨c1, hc1⟩
    rw [show i1.val = 127-(4*r.start.val+1) by omega] at hc1
    have : 1 ≤ i1.val := by omega
    step as ⟨i2, hi2⟩
    step with zeta i2 (by omega) as ⟨c2, hc2⟩
    rw [show i2.val = 127-(4*r.start.val+2) by omega] at hc2
    have : 1 ≤ i2.val := by omega
    step as ⟨i3, hi3⟩
    step with zeta i3 (by omega) as ⟨c3, hc3⟩
    rw [show i3.val = 127-(4*r.start.val+3) by omega] at hc3
    step with inner1 h lt cur' hc0 hc1 hc2 hc3 as ⟨w, hw⟩
    step as ⟨a, ha⟩
    subst a
    refine ⟨_, rfl, ?_, Product.advance hy hw⟩
    dsimp only
    omega

end MLKEM.Equivalence.Libcrux.Inverse
