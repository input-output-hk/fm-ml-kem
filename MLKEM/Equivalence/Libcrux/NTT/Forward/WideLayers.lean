import MLKEM.Equivalence.Libcrux.NTT.Forward.WideRound

/-! The three wide layers share a nested range loop. Its outer index
counts completed rounds and its inner index counts pairs of vectors. -/

namespace MLKEM.Equivalence.Libcrux.Transform
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable


variable {m n s : Nat} {f g : Poly}

theorem wideLoop (h : Layer n (16*s) f g) (bound : m+3328 ≤ 32767)
    (size : 2*s*n = 16) (small : 2*n ≤ 128)
    (z rounds stepSize : Usize) (hz : z.val+1 = n) (hr : rounds.val = n)
    (hs : stepSize.val = 16*s) (x : RE) (hx : Binomial.Centered m f x) :
    ntt.ntt_at_layer_4_plus_loop0 ops ⟨0#usize,rounds⟩ z x stepSize
      ⦃ r => r.1.val = 2*n-1 ∧ Binomial.Centered (m+3328) g r.2 ⦄ := by
  let inv := fun k (p : Usize × RE) => p.1.val+1 = n+k ∧ Rows m (m+3328) f g (2*s*k) p.2
  unfold ntt.ntt_at_layer_4_plus_loop0
  refine Matrix.forRange rounds _ inv _ _ ⟨hz, by simpa using (rowsStart (p := m+3328) (g := g) hx)⟩ ?_ ?_
  · rintro r ⟨t, y⟩ _ _ hn ⟨ht, hy⟩
    change t.val+1 = n+rounds.val at ht
    rw [hr, size] at hy
    simp only [ntt.ntt_at_layer_4_plus_loop0.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by dsimp; omega, rowsEnd hy⟩
  · rintro r r' ⟨t, y⟩ lt _ hn ⟨ht, hy⟩
    change t.val+1 = n+r.start.val at ht
    have hi : r.start.val < n := by omega
    have endIdx := Nat.mul_le_mul_left (2*s) hi
    rw [Nat.mul_succ, size] at endIdx
    simp only [ntt.ntt_at_layer_4_plus_loop0.body, hn, bind_ok]
    step as ⟨z', hz'⟩
    have e : r.start.val * stepSize.val = 8*(2*s*r.start.val) := by rw [hs]; ring
    step as ⟨i, hi'⟩
    step as ⟨o, ho⟩
    step as ⟨a, ha⟩
    step as ⟨p, hp⟩
    step as ⟨b, hb⟩
    step with wideRound h bound r.start.val hi endIdx z' p (by omega) (by omega)
      (by omega) a b (by omega) (by omega) y hy as ⟨w, hw⟩
    refine ⟨_, rfl, ?_, hw⟩
    dsimp only
    omega

theorem layer6 (h : Layer 2 64 f g) (bound : m+3328 ≤ 32767)
    (z : Usize) (hz : z.val = 1) (x : RE) (hx : Binomial.Centered m f x) (unused : Usize) :
    ntt.ntt_at_layer_4_plus ops z x 6#usize unused
      ⦃ r => r.1.val = 3 ∧ Binomial.Centered (m+3328) g r.2 ⦄ := by
  unfold ntt.ntt_at_layer_4_plus
  step as ⟨stepSize, hs⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  step as ⟨rounds, hr⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  exact wideLoop (s := 4) h bound (by decide) (by decide) z rounds stepSize
    (by omega) (by rw [hr]; decide) (by rw [hs, Nat.mod_eq_of_lt (by scalar_tac)]; decide) x hx

theorem layer5 (h : Layer 4 32 f g) (bound : m+3328 ≤ 32767)
    (z : Usize) (hz : z.val = 3) (x : RE) (hx : Binomial.Centered m f x) (unused : Usize) :
    ntt.ntt_at_layer_4_plus ops z x 5#usize unused
      ⦃ r => r.1.val = 7 ∧ Binomial.Centered (m+3328) g r.2 ⦄ := by
  unfold ntt.ntt_at_layer_4_plus
  step as ⟨stepSize, hs⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  step as ⟨rounds, hr⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  exact wideLoop (s := 2) h bound (by decide) (by decide) z rounds stepSize
    (by omega) (by rw [hr]; decide) (by rw [hs, Nat.mod_eq_of_lt (by scalar_tac)]; decide) x hx

theorem layer4 (h : Layer 8 16 f g) (bound : m+3328 ≤ 32767)
    (z : Usize) (hz : z.val = 7) (x : RE) (hx : Binomial.Centered m f x) (unused : Usize) :
    ntt.ntt_at_layer_4_plus ops z x 4#usize unused
      ⦃ r => r.1.val = 15 ∧ Binomial.Centered (m+3328) g r.2 ⦄ := by
  unfold ntt.ntt_at_layer_4_plus
  step as ⟨stepSize, hs⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  step as ⟨rounds, hr⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  exact wideLoop (s := 1) h bound (by decide) (by decide) z rounds stepSize
    (by omega) (by rw [hr]; decide) (by rw [hs, Nat.mod_eq_of_lt (by scalar_tac)]; decide) x hx

end MLKEM.Equivalence.Libcrux.Transform
