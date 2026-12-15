import Zswap.Equivalence.Libcrux.NTT.Forward.Transform

/-! The ciphertext component u takes the general Montgomery path even
at layer seven. Its decompressed coefficients may be as large as 3328. -/

namespace Zswap.Equivalence.Libcrux.Transform
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable


theorem firstWide (h : Layer 1 128 f g) (bound : m+3328 ≤ 32767)
    (z : Usize) (hz : z.val = 0) (x : RE) (hx : Binomial.Centered m f x) (unused : Usize) :
    ntt.ntt_at_layer_4_plus ops z x 7#usize unused
      ⦃ r => r.1.val = 1 ∧ Binomial.Centered (m+3328) g r.2 ⦄ := by
  unfold ntt.ntt_at_layer_4_plus
  step as ⟨stepSize, hs⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  step as ⟨rounds, hr⟩
  · rcases System.Platform.numBits_eq with e|e <;> rw [e] <;> decide
  exact wideLoop (s := 8) h bound (by decide) (by decide) z rounds stepSize
    (by omega) (by rw [hr]; decide) (by rw [hs, Nat.mod_eq_of_lt (by scalar_tac)]; decide) x hx

theorem vectorU (width : Usize) (f : Poly) (x : RE) (hx : Binomial.Centered 3328 f x) :
    ntt.ntt_vector_u width ops x ⦃ r => Binomial.Centered 1664 (Models.Gaudi.ntt f) r ⦄ := by
  have first : Layer 1 128 f (firstLayer f) := by
    have e : Layer 1 128 (stage f 1 256) (stage f 2 128) := layerStage f roots.1 (by decide)
    rwa [initialStage, firstStage] at e
  obtain ⟨g2, g3, g4, g5, g6, a, b, c, d, e, l⟩ :=
    (schedule f (Models.Gaudi.ntt f)).mpr rfl
  unfold ntt.ntt_vector_u
  step with firstWide first (by decide) 0#usize (by decide) x hx 3328#usize as ⟨z1,x1,hz1,h1⟩
  step as ⟨u,_⟩
  step with layer6 a (by decide) z1 hz1 x1 h1 u as ⟨z2,x2,hz2,h2⟩
  step as ⟨i, _⟩
  step with layer5 b (by decide) z2 hz2 x2 h2 i as ⟨z3, x3, hz3, h3⟩
  step as ⟨j, _⟩
  step with layer4 c (by decide) z3 hz3 x3 h3 j as ⟨z4, x4, hz4, h4⟩
  step as ⟨k, _⟩
  step with layer3 d (by decide) z4 hz4 x4 h4 k as ⟨z5, x5, hz5, h5⟩
  step as ⟨p, _⟩
  step with layer2 e (by decide) z5 hz5 x5 h5 p as ⟨z6, x6, hz6, h6⟩
  step as ⟨q, _⟩
  step with layer1 l (by decide) z6 hz6 x6 h6 q as ⟨_, x7, _, h7⟩
  have final : Binomial.Centered 31625 (Models.Gaudi.ntt f) x7 := by
    intro i hi le j hj
    obtain ⟨lo, up, eq⟩ := h7 i hi le j hj
    exact ⟨by omega, by omega, eq⟩
  exact Reduction.reduce _ _ final


end Zswap.Equivalence.Libcrux.Transform
