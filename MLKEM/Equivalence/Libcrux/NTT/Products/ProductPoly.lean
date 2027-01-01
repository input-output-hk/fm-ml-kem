import MLKEM.Equivalence.Libcrux.NTT.Products.ProductBlock

/-! Lift the quadratic products to all 128 pairs of the polynomial. -/

namespace MLKEM.Equivalence.Libcrux.Product
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Transform

variable {f g : Poly} {m n : Nat} {x y : RE}

def Written (f : Poly) (k : Nat) (x : RE) : Prop :=
  ∀ j (hj : j < 16), j < k → Block 2200 (values f j) (row x j hj)

theorem product (hx : Binomial.Centered m f x) (hy : Binomial.Centered n g y) (bound : m ≤ 4095 ∧ n ≤ 4095) :
    polynomial.PolynomialRingElement.ntt_multiply ops x y
      ⦃ r => Binomial.Centered 2200 (scalePoly (basemul f g)) r ⦄ := by
  have zero : polynomial.ZERO ops = .ok zeroRE := Portable.zero
  unfold polynomial.PolynomialRingElement.ntt_multiply polynomial.ntt_multiply
    polynomial.ntt_multiply_loop polynomial.VECTORS_IN_RING_ELEMENT
  rw [zero, bind_ok]
  refine Matrix.forRange 16#usize _ (Written (scalePoly (basemul f g))) _ _ ?_ ?_ ?_
  · intro j _ hj
    omega
  · intro r a _ _ hn h
    simp only [polynomial.ntt_multiply_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, fun j hj _ => h j hj hj⟩
  · intro r r' a lt _ hn h
    change r.start.val < 16 at lt
    simp only [polynomial.ntt_multiply_loop.body, hn, bind_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    have hu' : Block m (values f r.start.val) u := by rw [hu]; exact hx _ lt _
    have hv' : Block n (values g r.start.val) v := by rw [hv]; exact hy _ lt _
    step as ⟨i, hi⟩
    step as ⟨p0, hp0⟩
    step with zeta p0 (by omega) as ⟨c0, hc0⟩
    rw [show p0.val = 64+(4*r.start.val+0) by omega] at hc0
    step as ⟨a1, ha1⟩
    step as ⟨p1, hp1⟩
    step with zeta p1 (by omega) as ⟨c1, hc1⟩
    rw [show p1.val = 64+(4*r.start.val+1) by omega] at hc1
    step as ⟨a2, ha2⟩
    step as ⟨p2, hp2⟩
    step with zeta p2 (by omega) as ⟨c2, hc2⟩
    rw [show p2.val = 64+(4*r.start.val+2) by omega] at hc2
    step as ⟨a3, ha3⟩
    step as ⟨p3, hp3⟩
    step with zeta p3 (by omega) as ⟨c3, hc3⟩
    rw [show p3.val = 64+(4*r.start.val+3) by omega] at hc3
    step with block hu' hv' bound lt hc0 hc1 hc2 hc3 as ⟨w, hw⟩
    step as ⟨b, hb⟩
    subst b
    refine ⟨_, rfl, ?_⟩
    intro j hj hj'
    simp only [row, Matrix.atSet]
    by_cases e : j = r.start.val
    · subst j
      rw [if_pos rfl]
      exact hw
    · rw [if_neg e]
      exact h j hj (by omega)

end MLKEM.Equivalence.Libcrux.Product
