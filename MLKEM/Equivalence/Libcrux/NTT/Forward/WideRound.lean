import MLKEM.Equivalence.Libcrux.NTT.Forward.TransformRows

/-! For strides of at least 16, a round transforms two adjacent groups
of vectors. The inner loop advances through both groups in parallel. -/

namespace MLKEM.Equivalence.Libcrux.Transform
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable


def Span (m p : Nat) (f g : Poly) (off s k : Nat) (x : RE) : Prop :=
  off ≤ k ∧ ∀ j (hj : j < 16),
    if j < k ∨ (off+s ≤ j ∧ j < k+s) then Block p (values g j) (row x j hj)
    else Block m (values f j) (row x j hj)

variable {m p n off s k : Nat} {f g : Poly} {x : RE}

theorem spanStart (h : Rows m p f g off x) : Span m p f g off s off x := by
  refine ⟨le_rfl, ?_⟩
  intro j hj
  simp only [show (j < off ∨ off+s ≤ j ∧ j < off+s) ↔ j < off by omega]
  exact h j hj

theorem spanEnd (h : Span m p f g off s (off+s) x) : Rows m p f g (off+2*s) x := by
  intro j hj
  simp only [show j < off+2*s ↔ (j < off+s ∨ off+s ≤ j ∧ j < off+s+s) by omega]
  exact h.2 j hj

theorem spanNext {a b : Usize} {u v : PV} (h : Span m p f g off s a.val x)
    (lt : a.val < off+s) (hb : b.val = a.val+s)
    (hu : Block p (values g a.val) u)
    (hv : Block p (values g b.val) v) :
    Span m p f g off s (a.val+1) ⟨(x.coefficients.set a u).set b v⟩ := by
  have le := h.1
  refine ⟨by omega, ?_⟩
  intro j hj
  simp only [row, Matrix.atSet]
  by_cases e : j = a.val
  · subst j
    rw [if_pos (by omega), if_neg (by omega), if_pos rfl]
    exact hu
  by_cases e' : j = b.val
  · subst j
    rw [if_pos (by omega), if_pos rfl]
    exact hv
  simp only [if_neg e', if_neg e, show (j < a.val+1 ∨ off+s ≤ j ∧ j < a.val+1+s) ↔
    (j < a.val ∨ off+s ≤ j ∧ j < a.val+s) by omega]
  exact h.2 j hj

theorem spanPair (h : Layer n (16*s) f g) (i : Nat) (hi : i < n)
    (hk : 2*s*i ≤ k) (lt : k < 2*s*i+s) (j : Nat) (hj : j < 16) :
    values g k j = values f k j + values f (k+s) j * root (n+i) ∧
    values g (k+s) j = values f k j - values f (k+s) j * root (n+i) := by
  have rel := h i hi ((k-2*s*i)*16+j) (by omega)
  dsimp only at rel
  rw [show 2*(16*s)*i = 16*(2*s*i) by ring,
    show 16*(2*s*i)+((k-2*s*i)*16+j) = k*16+j by omega,
    show k*16+j+16*s = (k+s)*16+j by omega] at rel
  exact rel

theorem spanStep (h : Layer n (16*s) f g) (bound : m+3328 ≤ 32767)
    (i : Nat) (hi : i < n) (endIdx : 2*s*i+2*s ≤ 16)
    (z stepSize : Usize) (hz : z.val = n+i) (small : z.val < 128) (hs : stepSize.val = s)
    (r r' : Range) (lt : r.start.val < 2*s*i+s) (hn : Matrix.Next r = .ok (some r.start,r'))
    (hx : Span m (m+3328) f g (2*s*i) s r.start.val x) :
    ntt.ntt_at_layer_4_plus_loop0_loop0.body ops z stepSize r x
      ⦃ w => ∃ a, w = .cont (r',a) ∧ Span m (m+3328) f g (2*s*i) s (r.start.val+1) a ⦄ := by
  have le := hx.1
  simp only [ntt.ntt_at_layer_4_plus_loop0_loop0.body, hn, bind_ok]
  step as ⟨a, ha⟩
  step as ⟨p, hp⟩
  step as ⟨b, hb⟩
  have hA := hx.2 r.start.val (by omega)
  have hB := hx.2 p.val (by omega)
  rw [if_neg (by omega)] at hA hB
  have ca : Block m (values f r.start.val) a := by rw [ha]; exact hA
  have cb : Block m (values f p.val) b := by rw [hb]; exact hB
  step with zeta z small as ⟨c, hc⟩
  rw [hz] at hc
  step with acrossBlocks ca cb bound hc as ⟨u, v, hu, hv⟩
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

theorem wideRound (h : Layer n (16*s) f g) (bound : m+3328 ≤ 32767)
    (i : Nat) (hi : i < n) (endIdx : 2*s*i+2*s ≤ 16)
    (z stepSize : Usize) (hz : z.val = n+i) (small : z.val < 128) (hs : stepSize.val = s)
    (a b : Usize) (ha : a.val = 2*s*i) (hb : b.val = 2*s*i+s)
    (x : RE) (hx : Rows m (m+3328) f g (2*s*i) x) :
    ntt.ntt_at_layer_4_plus_loop0_loop0 ops ⟨a,b⟩ z x stepSize
      ⦃ w => Rows m (m+3328) f g (2*s*(i+1)) w ⦄ := by
  unfold ntt.ntt_at_layer_4_plus_loop0_loop0
  refine Matrix.forInterval a b (by omega) _ (Span m (m+3328) f g (2*s*i) s) _ _ ?_ ?_ ?_
  · rw [ha]
    exact spanStart hx
  · intro r y _ _ hn hy
    simp only [ntt.ntt_at_layer_4_plus_loop0_loop0.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    rw [hb] at hy
    rw [Nat.mul_succ]
    exact ⟨_, rfl, spanEnd hy⟩
  · intro r r' y lt _ hn hy
    exact spanStep h bound i hi endIdx z stepSize hz small hs r r' (by omega) hn hy

end MLKEM.Equivalence.Libcrux.Transform
