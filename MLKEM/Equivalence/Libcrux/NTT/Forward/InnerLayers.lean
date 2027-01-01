import MLKEM.Equivalence.Libcrux.NTT.Forward.InnerButterflies
import MLKEM.Equivalence.Libcrux.NTT.Forward.TransformRows

/-! Each vector consumes one, two or four successive table entries. -/

namespace MLKEM.Equivalence.Libcrux.Transform
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable


variable {m : Nat} {f g : Poly}

theorem layer3 (h : Layer 16 8 f g) (bound : m+3328 ≤ 32767)
    (z : Usize) (hz : z.val = 15) (x : RE) (hx : Binomial.Centered m f x) (unused : Usize) :
    ntt.ntt_at_layer_3 ops z x unused
      ⦃ r => r.1.val = 31 ∧ Binomial.Centered (m+3328) g r.2 ⦄ := by
  let inv := fun k (p : Usize × RE) => p.1.val = 15+1*k ∧ Rows m (m+3328) f g k p.2
  unfold ntt.ntt_at_layer_3 ntt.ntt_at_layer_3_loop
  refine Matrix.forRange 16#usize _ inv _ _ ⟨by simpa using hz, rowsStart hx⟩ ?_ ?_
  · rintro r ⟨t, y⟩ _ _ hn ⟨ht, hy⟩
    simp only [ntt.ntt_at_layer_3_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ht, rowsEnd hy⟩
  · rintro r r' ⟨t, y⟩ lt _ hn ⟨ht, hy⟩
    change r.start.val < 16 at lt
    change t.val = 15+1*r.start.val at ht
    simp only [ntt.ntt_at_layer_3_loop.body, hn, bind_ok]
    step as ⟨i0, hi0⟩
    step as ⟨v, hv⟩
    have cur := hy r.start.val lt
    rw [if_neg (by omega)] at cur
    have cur' : Block m (values f r.start.val) v := by rw [hv]; exact cur
    step with zeta i0 (by omega) as ⟨c0, hc0⟩
    rw [show i0.val = 16+(1*r.start.val+0) by omega] at hc0
    step with inner3 h bound lt cur' hc0 as ⟨w, hw⟩
    step as ⟨a, ha⟩
    subst a
    refine ⟨_, rfl, ?_, rowsNext r.start w hy hw⟩
    dsimp only
    omega

theorem layer2 (h : Layer 32 4 f g) (bound : m+3328 ≤ 32767)
    (z : Usize) (hz : z.val = 31) (x : RE) (hx : Binomial.Centered m f x) (unused : Usize) :
    ntt.ntt_at_layer_2 ops z x unused
      ⦃ r => r.1.val = 63 ∧ Binomial.Centered (m+3328) g r.2 ⦄ := by
  let inv := fun k (p : Usize × RE) => p.1.val = 31+2*k ∧ Rows m (m+3328) f g k p.2
  unfold ntt.ntt_at_layer_2 ntt.ntt_at_layer_2_loop
  refine Matrix.forRange 16#usize _ inv _ _ ⟨by simpa using hz, rowsStart hx⟩ ?_ ?_
  · rintro r ⟨t, y⟩ _ _ hn ⟨ht, hy⟩
    simp only [ntt.ntt_at_layer_2_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ht, rowsEnd hy⟩
  · rintro r r' ⟨t, y⟩ lt _ hn ⟨ht, hy⟩
    change r.start.val < 16 at lt
    change t.val = 31+2*r.start.val at ht
    simp only [ntt.ntt_at_layer_2_loop.body, hn, bind_ok]
    step as ⟨i0, hi0⟩
    step as ⟨v, hv⟩
    have cur := hy r.start.val lt
    rw [if_neg (by omega)] at cur
    have cur' : Block m (values f r.start.val) v := by rw [hv]; exact cur
    step with zeta i0 (by omega) as ⟨c0, hc0⟩
    rw [show i0.val = 32+(2*r.start.val+0) by omega] at hc0
    step as ⟨i1, hi1⟩
    step with zeta i1 (by omega) as ⟨c1, hc1⟩
    rw [show i1.val = 32+(2*r.start.val+1) by omega] at hc1
    step with inner2 h bound lt cur' hc0 hc1 as ⟨w, hw⟩
    step as ⟨a, ha⟩
    subst a
    refine ⟨_, rfl, ?_, rowsNext r.start w hy hw⟩
    dsimp only
    omega

theorem layer1 (h : Layer 64 2 f g) (bound : m+3328 ≤ 32767)
    (z : Usize) (hz : z.val = 63) (x : RE) (hx : Binomial.Centered m f x) (unused : Usize) :
    ntt.ntt_at_layer_1 ops z x unused
      ⦃ r => r.1.val = 127 ∧ Binomial.Centered (m+3328) g r.2 ⦄ := by
  let inv := fun k (p : Usize × RE) => p.1.val = 63+4*k ∧ Rows m (m+3328) f g k p.2
  unfold ntt.ntt_at_layer_1 ntt.ntt_at_layer_1_loop
  refine Matrix.forRange 16#usize _ inv _ _ ⟨by simpa using hz, rowsStart hx⟩ ?_ ?_
  · rintro r ⟨t, y⟩ _ _ hn ⟨ht, hy⟩
    simp only [ntt.ntt_at_layer_1_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, ht, rowsEnd hy⟩
  · rintro r r' ⟨t, y⟩ lt _ hn ⟨ht, hy⟩
    change r.start.val < 16 at lt
    change t.val = 63+4*r.start.val at ht
    simp only [ntt.ntt_at_layer_1_loop.body, hn, bind_ok]
    step as ⟨i0, hi0⟩
    step as ⟨v, hv⟩
    have cur := hy r.start.val lt
    rw [if_neg (by omega)] at cur
    have cur' : Block m (values f r.start.val) v := by rw [hv]; exact cur
    step with zeta i0 (by omega) as ⟨c0, hc0⟩
    rw [show i0.val = 64+(4*r.start.val+0) by omega] at hc0
    step as ⟨i1, hi1⟩
    step with zeta i1 (by omega) as ⟨c1, hc1⟩
    rw [show i1.val = 64+(4*r.start.val+1) by omega] at hc1
    step as ⟨i2, hi2⟩
    step with zeta i2 (by omega) as ⟨c2, hc2⟩
    rw [show i2.val = 64+(4*r.start.val+2) by omega] at hc2
    step as ⟨i3, hi3⟩
    step with zeta i3 (by omega) as ⟨c3, hc3⟩
    rw [show i3.val = 64+(4*r.start.val+3) by omega] at hc3
    step with inner1 h bound lt cur' hc0 hc1 hc2 hc3 as ⟨w, hw⟩
    step as ⟨a, ha⟩
    subst a
    refine ⟨_, rfl, ?_, rowsNext r.start w hy hw⟩
    dsimp only
    omega

end MLKEM.Equivalence.Libcrux.Transform
