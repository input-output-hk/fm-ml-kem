import Zswap.Equivalence.Libcrux.NTT.Forward.TransformMath

/-! The three innermost layers perform eight butterflies inside each vector.
The list records which lanes hold outputs of the current layer. -/

namespace Zswap.Equivalence.Libcrux.Transform
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

def PartialBlock (m : Nat) (f g : Poly) (k : Nat) (done : List Nat) (v : PV) : Prop :=
  ∀ l < 16, if l ∈ done then Bounded (m+3328) (values g k l) v.elements.val[l]!
    else Bounded m (values f k l) v.elements.val[l]!

variable {m n b k : Nat} {f g : Poly}

theorem tick (h : Layer n b f g) (bound : m+3328 ≤ 32767)
    {done : List Nat} {v : PV} (hv : PartialBlock m f g k done v)
    (i j : Nat) (hi : i < n) (hj : j < b)
    {c : I16} (hc : Twiddle (root (n+i)) c) (a d : Usize)
    (ha : a.val < 16) (hd : d.val < 16) (fresh : a.val ∉ done ∧ d.val ∉ done)
    (pos : 2*b*i+j = k*16+a.val) (stride : a.val+b = d.val) :
    vector.portable.ntt.ntt_step v c a d
      ⦃ r => PartialBlock m f g k (a.val :: d.val :: done) r ⦄ := by
  have x := hv a.val ha
  have y := hv d.val hd
  rw [if_neg fresh.1] at x
  rw [if_neg fresh.2] at y
  have rel := h i hi j hj
  dsimp only at rel
  rw [pos, Nat.add_assoc, stride] at rel
  step with butterfly v c a d ha hd (by omega) bound x y hc as ⟨r, spec⟩
  obtain ⟨l, u, rest⟩ := spec
  intro t ht
  by_cases left : t = a.val
  · subst t
    rw [if_pos (by simp), values, rel.1]
    exact l
  by_cases right : t = d.val
  · subst t
    rw [if_pos (by simp), values, rel.2]
    exact u
  simp only [List.mem_cons, left, right, false_or, rest t left right]
  exact hv t ht

theorem complete {s : List Nat} {v : PV} (h : PartialBlock m f g k s v)
    (hs : ∀ i : Fin 16, i.val ∈ s) : Block (m+3328) (values g k) v := by
  intro j hj
  have a := h j hj
  rw [if_pos (hs ⟨j,hj⟩)] at a
  exact a

theorem inner3 (h : Layer 16 8 f g) (bound : m+3328 ≤ 32767)
    (hk : k < 16) {v : PV} (hv : Block m (values f k) v) {c0 : I16}
    (hc0 : Twiddle (root (16+(1*k+0))) c0) :
    ops.ntt_layer_3_step v c0 ⦃ r => Block (m+3328) (values g k) r ⦄ := by
  change vector.portable.ntt.ntt_layer_3_step v c0 ⦃ _ ⦄
  unfold vector.portable.ntt.ntt_layer_3_step
  have p0 : PartialBlock m f g k [] v := by
    intro j hj
    rw [if_neg (by simp)]
    exact hv j hj
  step with tick h bound p0 (1*k+0) 0 (by omega) (by decide) hc0 0#usize 8#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v1, p1⟩
  step with tick h bound p1 (1*k+0) 1 (by omega) (by decide) hc0 1#usize 9#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v2, p2⟩
  step with tick h bound p2 (1*k+0) 2 (by omega) (by decide) hc0 2#usize 10#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v3, p3⟩
  step with tick h bound p3 (1*k+0) 3 (by omega) (by decide) hc0 3#usize 11#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v4, p4⟩
  step with tick h bound p4 (1*k+0) 4 (by omega) (by decide) hc0 4#usize 12#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v5, p5⟩
  step with tick h bound p5 (1*k+0) 5 (by omega) (by decide) hc0 5#usize 13#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v6, p6⟩
  step with tick h bound p6 (1*k+0) 6 (by omega) (by decide) hc0 6#usize 14#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v7, p7⟩
  step with tick h bound p7 (1*k+0) 7 (by omega) (by decide) hc0 7#usize 15#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v8, p8⟩
  exact complete p8 (by decide)

theorem inner2 (h : Layer 32 4 f g) (bound : m+3328 ≤ 32767)
    (hk : k < 16) {v : PV} (hv : Block m (values f k) v) {c0 c1 : I16}
    (hc0 : Twiddle (root (32+(2*k+0))) c0)
    (hc1 : Twiddle (root (32+(2*k+1))) c1) :
    ops.ntt_layer_2_step v c0 c1 ⦃ r => Block (m+3328) (values g k) r ⦄ := by
  change vector.portable.ntt.ntt_layer_2_step v c0 c1 ⦃ _ ⦄
  unfold vector.portable.ntt.ntt_layer_2_step
  have p0 : PartialBlock m f g k [] v := by
    intro j hj
    rw [if_neg (by simp)]
    exact hv j hj
  step with tick h bound p0 (2*k+0) 0 (by omega) (by decide) hc0 0#usize 4#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v1, p1⟩
  step with tick h bound p1 (2*k+0) 1 (by omega) (by decide) hc0 1#usize 5#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v2, p2⟩
  step with tick h bound p2 (2*k+0) 2 (by omega) (by decide) hc0 2#usize 6#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v3, p3⟩
  step with tick h bound p3 (2*k+0) 3 (by omega) (by decide) hc0 3#usize 7#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v4, p4⟩
  step with tick h bound p4 (2*k+1) 0 (by omega) (by decide) hc1 8#usize 12#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v5, p5⟩
  step with tick h bound p5 (2*k+1) 1 (by omega) (by decide) hc1 9#usize 13#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v6, p6⟩
  step with tick h bound p6 (2*k+1) 2 (by omega) (by decide) hc1 10#usize 14#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v7, p7⟩
  step with tick h bound p7 (2*k+1) 3 (by omega) (by decide) hc1 11#usize 15#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v8, p8⟩
  exact complete p8 (by decide)

theorem inner1 (h : Layer 64 2 f g) (bound : m+3328 ≤ 32767)
    (hk : k < 16) {v : PV} (hv : Block m (values f k) v) {c0 c1 c2 c3 : I16}
    (hc0 : Twiddle (root (64+(4*k+0))) c0)
    (hc1 : Twiddle (root (64+(4*k+1))) c1)
    (hc2 : Twiddle (root (64+(4*k+2))) c2)
    (hc3 : Twiddle (root (64+(4*k+3))) c3) :
    ops.ntt_layer_1_step v c0 c1 c2 c3 ⦃ r => Block (m+3328) (values g k) r ⦄ := by
  change vector.portable.ntt.ntt_layer_1_step v c0 c1 c2 c3 ⦃ _ ⦄
  unfold vector.portable.ntt.ntt_layer_1_step
  have p0 : PartialBlock m f g k [] v := by
    intro j hj
    rw [if_neg (by simp)]
    exact hv j hj
  step with tick h bound p0 (4*k+0) 0 (by omega) (by decide) hc0 0#usize 2#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v1, p1⟩
  step with tick h bound p1 (4*k+0) 1 (by omega) (by decide) hc0 1#usize 3#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v2, p2⟩
  step with tick h bound p2 (4*k+1) 0 (by omega) (by decide) hc1 4#usize 6#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v3, p3⟩
  step with tick h bound p3 (4*k+1) 1 (by omega) (by decide) hc1 5#usize 7#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v4, p4⟩
  step with tick h bound p4 (4*k+2) 0 (by omega) (by decide) hc2 8#usize 10#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v5, p5⟩
  step with tick h bound p5 (4*k+2) 1 (by omega) (by decide) hc2 9#usize 11#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v6, p6⟩
  step with tick h bound p6 (4*k+3) 0 (by omega) (by decide) hc3 12#usize 14#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v7, p7⟩
  step with tick h bound p7 (4*k+3) 1 (by omega) (by decide) hc3 13#usize 15#usize
    (by decide) (by decide) (by decide) (by simp; omega) (by decide) as ⟨v8, p8⟩
  exact complete p8 (by decide)

end Zswap.Equivalence.Libcrux.Transform
