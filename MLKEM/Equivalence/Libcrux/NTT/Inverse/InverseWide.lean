import MLKEM.Equivalence.Libcrux.NTT.Inverse.InverseRound

/-! The inverse wide rounds finish when the index has dropped from
twice the number of rounds to exactly the number of rounds. -/

namespace MLKEM.Equivalence.Libcrux.Inverse
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Transform (Twiddle root zeta Block Bounded values row)

open Transform (Rows rowsStart rowsEnd)
variable {n s : Nat} {f g : Poly}

theorem wideLoop (h : Layer n (16*s) f g)
    (size : 2*s*n = 16) (small : 2*n ≤ 128)
    (z rounds stepSize : Usize) (hz : z.val = 2*n) (hr : rounds.val = n)
    (hs : stepSize.val = 16*s) (x : RE) (hx : Binomial.Centered 8800 f x) :
    invert_ntt.invert_ntt_at_layer_4_plus_loop0 ops ⟨0#usize,rounds⟩ z x stepSize
      ⦃ r => r.1.val = n ∧ Binomial.Centered 8800 g r.2 ⦄ := by
  let inv := fun k (p : Usize × RE) => p.1.val = 2*n-k ∧ Rows 8800 8800 f g (2*s*k) p.2
  unfold invert_ntt.invert_ntt_at_layer_4_plus_loop0
  refine Matrix.forRange rounds _ inv _ _ ⟨hz, by simpa using (rowsStart (p := 8800) (g := g) hx)⟩ ?_ ?_
  · rintro r ⟨t, y⟩ _ _ hn ⟨ht, hy⟩
    change t.val = 2*n-rounds.val at ht
    rw [hr, size] at hy
    simp only [invert_ntt.invert_ntt_at_layer_4_plus_loop0.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by dsimp; omega, rowsEnd hy⟩
  · rintro r r' ⟨t, y⟩ lt _ hn ⟨ht, hy⟩
    change t.val = 2*n-r.start.val at ht
    have hi : r.start.val < n := by omega
    have endIdx := Nat.mul_le_mul_left (2*s) hi
    rw [Nat.mul_succ, size] at endIdx
    simp only [invert_ntt.invert_ntt_at_layer_4_plus_loop0.body, hn, bind_ok]
    unfold vector.traits.FIELD_ELEMENTS_IN_VECTOR
    step as ⟨z', hz'⟩
    · change 1 ≤ t.val
      omega
    have e : r.start.val * stepSize.val = 8*(2*s*r.start.val) := by rw [hs]; ring
    step as ⟨i, hi'⟩
    step as ⟨o, ho⟩
    step as ⟨a, ha⟩
    step as ⟨p, hp⟩
    step as ⟨b, hb⟩
    step with wideRound h r.start.val hi endIdx z' p (by omega) (by omega)
      (by omega) a b (by omega) (by omega) y hy as ⟨w, hw⟩
    refine ⟨_, rfl, ?_, hw⟩
    dsimp only
    omega


theorem layer4 (h : Layer 8 16 f g)
    (z : Usize) (hz : z.val = 16) (x : RE) (hx : Binomial.Centered 8800 f x) :
    invert_ntt.invert_ntt_at_layer_4_plus ops z x 4#usize
      ⦃ r => r.1.val = 8 ∧ Binomial.Centered 8800 g r.2 ⦄ := by
  unfold invert_ntt.invert_ntt_at_layer_4_plus
  step as ⟨stepSize, hs⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  step as ⟨rounds, hr⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  exact wideLoop (s := 1) h (by decide) (by decide) z rounds stepSize
    (by omega) (by rw [hr]; decide) (by rw [hs, Nat.mod_eq_of_lt (by scalar_tac)]; decide) x hx

theorem layer5 (h : Layer 4 32 f g)
    (z : Usize) (hz : z.val = 8) (x : RE) (hx : Binomial.Centered 8800 f x) :
    invert_ntt.invert_ntt_at_layer_4_plus ops z x 5#usize
      ⦃ r => r.1.val = 4 ∧ Binomial.Centered 8800 g r.2 ⦄ := by
  unfold invert_ntt.invert_ntt_at_layer_4_plus
  step as ⟨stepSize, hs⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  step as ⟨rounds, hr⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  exact wideLoop (s := 2) h (by decide) (by decide) z rounds stepSize
    (by omega) (by rw [hr]; decide) (by rw [hs, Nat.mod_eq_of_lt (by scalar_tac)]; decide) x hx

theorem layer6 (h : Layer 2 64 f g)
    (z : Usize) (hz : z.val = 4) (x : RE) (hx : Binomial.Centered 8800 f x) :
    invert_ntt.invert_ntt_at_layer_4_plus ops z x 6#usize
      ⦃ r => r.1.val = 2 ∧ Binomial.Centered 8800 g r.2 ⦄ := by
  unfold invert_ntt.invert_ntt_at_layer_4_plus
  step as ⟨stepSize, hs⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  step as ⟨rounds, hr⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  exact wideLoop (s := 4) h (by decide) (by decide) z rounds stepSize
    (by omega) (by rw [hr]; decide) (by rw [hs, Nat.mod_eq_of_lt (by scalar_tac)]; decide) x hx

theorem layer7 (h : Layer 1 128 f g)
    (z : Usize) (hz : z.val = 2) (x : RE) (hx : Binomial.Centered 8800 f x) :
    invert_ntt.invert_ntt_at_layer_4_plus ops z x 7#usize
      ⦃ r => r.1.val = 1 ∧ Binomial.Centered 8800 g r.2 ⦄ := by
  unfold invert_ntt.invert_ntt_at_layer_4_plus
  step as ⟨stepSize, hs⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  step as ⟨rounds, hr⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  exact wideLoop (s := 8) h (by decide) (by decide) z rounds stepSize
    (by omega) (by rw [hr]; decide) (by rw [hs, Nat.mod_eq_of_lt (by scalar_tac)]; decide) x hx

end MLKEM.Equivalence.Libcrux.Inverse
