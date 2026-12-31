import MLKEM.Equivalence.Libcrux.NTT.Inverse.InverseButterfly
import MLKEM.Equivalence.Libcrux.NTT.Forward.WideRound

/-! The inverse wide rounds reuse the same block ranges as the forward
rounds, with reversed twiddles and reduction after every butterfly. -/

namespace MLKEM.Equivalence.Libcrux.Inverse
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Transform (Twiddle root zeta Block Bounded values row)

open Transform (Span spanStart spanNext spanEnd Rows)
variable {n s k : Nat} {f g : Poly} {x : RE}

theorem spanPair (h : Layer n (16*s) f g) (i : Nat) (hi : i < n)
    (hk : 2*s*i ≤ k) (lt : k < 2*s*i+s) (j : Nat) (hj : j < 16) :
    values g k j = values f k j + values f (k+s) j ∧
    values g (k+s) j = (values f (k+s) j - values f k j) * root (2*n-1-i) := by
  have rel := h i hi ((k-2*s*i)*16+j) (by omega)
  dsimp only at rel
  rw [show 2*(16*s)*i = 16*(2*s*i) by ring,
    show 16*(2*s*i)+((k-2*s*i)*16+j) = k*16+j by omega,
    show k*16+j+16*s = (k+s)*16+j by omega] at rel
  exact rel

theorem spanStep (h : Layer n (16*s) f g)
    (i : Nat) (hi : i < n) (endIdx : 2*s*i+2*s ≤ 16)
    (z stepSize : Usize) (hz : z.val = 2*n-1-i) (small : z.val < 128) (hs : stepSize.val = s)
    (r r' : Range) (lt : r.start.val < 2*s*i+s) (hn : Matrix.Next r = .ok (some r.start,r'))
    (hx : Span 8800 8800 f g (2*s*i) s r.start.val x) :
    invert_ntt.invert_ntt_at_layer_4_plus_loop0_loop0.body ops z stepSize r x
      ⦃ w => ∃ a, w = .cont (r',a) ∧ Span 8800 8800 f g (2*s*i) s (r.start.val+1) a ⦄ := by
  have le := hx.1
  simp only [invert_ntt.invert_ntt_at_layer_4_plus_loop0_loop0.body, hn, bind_ok]
  step as ⟨a, ha⟩
  step as ⟨p, hp⟩
  step as ⟨b, hb⟩
  have hA := hx.2 r.start.val (by omega)
  have hB := hx.2 p.val (by omega)
  rw [if_neg (by omega)] at hA hB
  have ca : Block 8800 (values f r.start.val) a := by rw [ha]; exact hA
  have cb : Block 8800 (values f p.val) b := by rw [hb]; exact hB
  step with zeta z small as ⟨c, hc⟩
  rw [hz] at hc
  step with acrossBlocks ca cb hc as ⟨u, v, hu, hv⟩
  step as ⟨t, ht⟩
  step as ⟨w, hw⟩
  subst w t
  refine ⟨_, rfl, spanNext hx lt (by omega) ?_ ?_⟩
  · intro j hj
    have eq := (spanPair h i hi le lt j hj).1
    rw [← hs, ← hp] at eq
    change Bounded _ (values g r.start.val j) _
    rw [eq]
    exact hu j hj
  · intro j hj
    have eq := (spanPair h i hi le lt j hj).2
    rw [← hs, ← hp] at eq
    change Bounded _ (values g p.val j) _
    rw [eq]
    exact hv j hj

theorem wideRound (h : Layer n (16*s) f g)
    (i : Nat) (hi : i < n) (endIdx : 2*s*i+2*s ≤ 16)
    (z stepSize : Usize) (hz : z.val = 2*n-1-i) (small : z.val < 128) (hs : stepSize.val = s)
    (a b : Usize) (ha : a.val = 2*s*i) (hb : b.val = 2*s*i+s)
    (x : RE) (hx : Rows 8800 8800 f g (2*s*i) x) :
    invert_ntt.invert_ntt_at_layer_4_plus_loop0_loop0 ops ⟨a,b⟩ z x stepSize
      ⦃ w => Rows 8800 8800 f g (2*s*(i+1)) w ⦄ := by
  unfold invert_ntt.invert_ntt_at_layer_4_plus_loop0_loop0
  refine Matrix.forInterval a b (by omega) _ (Span 8800 8800 f g (2*s*i) s) _ _ ?_ ?_ ?_
  · rw [ha]
    exact spanStart hx
  · intro r y _ _ hn hy
    simp only [invert_ntt.invert_ntt_at_layer_4_plus_loop0_loop0.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    rw [hb] at hy
    rw [Nat.mul_succ]
    exact ⟨_, rfl, spanEnd hy⟩
  · intro r r' y lt _ hn hy
    exact spanStep h i hi endIdx z stepSize hz small hs r r' (by omega) hn hy

end MLKEM.Equivalence.Libcrux.Inverse
