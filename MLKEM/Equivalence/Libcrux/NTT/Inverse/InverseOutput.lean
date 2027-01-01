import MLKEM.Equivalence.Libcrux.NTT.Inverse.Inverse

/-! Complete the inverse transform in each of its three callers. -/

namespace MLKEM.Equivalence.Libcrux.Inverse
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Transform (Twiddle root zeta Block Bounded values row)

theorem readNeg (f : Poly) (k : Nat) (hk : k < 256) :
    (polyNeg f).getD k 0 = -f.getD k 0 := by
  simp only [Packing.getD _ _ hk, polyNeg, Vector.getElem_map]

variable {f g h : Poly} {x y z : RE}

theorem addError (hx : Binomial.Centered 1664 (pending f) x)
    (hy : Binomial.Centered 2 g y) :
    polynomial.PolynomialRingElement.add_error_reduce ops x y
      ⦃ r => Binomial.Centered 1664 (polyAdd f g) r ⦄ := by
  unfold polynomial.PolynomialRingElement.add_error_reduce polynomial.add_error_reduce
    polynomial.add_error_reduce_loop polynomial.VECTORS_IN_RING_ELEMENT
  let inv := fun k (a : RE) => Product.Progress 1664 1664 (pending f)
    (polyAdd f g) k a.coefficients
  refine Matrix.forRange 16#usize _ inv _ _ (Product.initial hx) ?_ ?_
  · intro r a _ _ hn H
    simp only [polynomial.add_error_reduce_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, Product.finish H⟩
  · intro r r' a lt _ hn H
    change r.start.val < 16 at lt
    simp only [polynomial.add_error_reduce_loop.body, hn, bind_ok]
    step as ⟨u, hu⟩
    have cur := H r.start.val lt
    rw [if_neg (by omega)] at cur
    have input : Block 1664 (values (pending f) r.start.val) u := by rw [hu]; exact cur
    step with normalize lt input as ⟨b,hb⟩
    step as ⟨v,hv⟩
    have rhs : Block 2 (values g r.start.val) v := by rw [hv]; exact hy _ lt _
    step with Transform.add hb rhs (by decide) as ⟨s,hs⟩
    have ready : Lanes (Reduction.Lane 31625 (polyAdd f g) r.start.val) s := by
      intro j hj
      obtain ⟨lo,up,eq⟩ := hs j hj
      refine ⟨by omega, by omega, ?_⟩
      rw [Product.readAdd _ _ _ (by omega)]
      exact eq
    step with Reduction.block _ _ s ready as ⟨w',hw'⟩
    step as ⟨c,hc⟩
    subst c
    exact ⟨_, rfl, Product.advance H hw'⟩

theorem messageError (hx : Binomial.Centered 1664 (pending f) x)
    (hy : Binomial.Centered 2 g y) (hz : Binomial.Centered 3328 h z) :
    polynomial.PolynomialRingElement.add_message_error_reduce ops y z x
      ⦃ r => Binomial.Centered 1664 (polyAdd (polyAdd f g) h) r ⦄ := by
  unfold polynomial.PolynomialRingElement.add_message_error_reduce polynomial.add_message_error_reduce
    polynomial.add_message_error_reduce_loop polynomial.VECTORS_IN_RING_ELEMENT
  let inv := fun k (a : RE) => Product.Progress 1664 1664 (pending f)
    (polyAdd (polyAdd f g) h) k a.coefficients
  refine Matrix.forRange 16#usize _ inv _ _ (Product.initial hx) ?_ ?_
  · intro r a _ _ hn H
    simp only [polynomial.add_message_error_reduce_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, Product.finish H⟩
  · intro r r' a lt _ hn H
    change r.start.val < 16 at lt
    simp only [polynomial.add_message_error_reduce_loop.body, hn, bind_ok]
    step as ⟨u, hu⟩
    have cur := H r.start.val lt
    rw [if_neg (by omega)] at cur
    have input : Block 1664 (values (pending f) r.start.val) u := by rw [hu]; exact cur
    step with normalize lt input as ⟨b,hb⟩
    step as ⟨v,hv⟩
    have rhs : Block 2 (values g r.start.val) v := by rw [hv]; exact hy _ lt _
    step as ⟨w,hw⟩
    have msg : Block 3328 (values h r.start.val) w := by rw [hw]; exact hz _ lt _
    step with Transform.add rhs msg (by decide) as ⟨t,ht⟩
    step with Transform.add hb ht (by decide) as ⟨s,hs⟩
    have ready : Lanes (Reduction.Lane 31625 (polyAdd (polyAdd f g) h) r.start.val) s := by
      intro j hj
      obtain ⟨lo,up,eq⟩ := hs j hj
      refine ⟨by omega, by omega, ?_⟩
      rw [Product.readAdd _ _ _ (by omega), Product.readAdd _ _ _ (by omega), add_assoc]
      exact eq
    step with Reduction.block _ _ s ready as ⟨w',hw'⟩
    step as ⟨c,hc⟩
    subst c
    exact ⟨_, rfl, Product.advance H hw'⟩

theorem subtract (hx : Binomial.Centered 1664 (pending f) x)
    (hy : Binomial.Centered 3328 g y) :
    polynomial.PolynomialRingElement.subtract_reduce ops y x
      ⦃ r => Binomial.Centered 1664 (polyAdd g (polyNeg f)) r ⦄ := by
  unfold polynomial.PolynomialRingElement.subtract_reduce polynomial.subtract_reduce
    polynomial.subtract_reduce_loop polynomial.VECTORS_IN_RING_ELEMENT
  let inv := fun k (a : RE) => Product.Progress 1664 1664 (pending f)
    (polyAdd g (polyNeg f)) k a.coefficients
  refine Matrix.forRange 16#usize _ inv _ _ (Product.initial hx) ?_ ?_
  · intro r a _ _ hn H
    simp only [polynomial.subtract_reduce_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, Product.finish H⟩
  · intro r r' a lt _ hn H
    change r.start.val < 16 at lt
    simp only [polynomial.subtract_reduce_loop.body, hn, bind_ok]
    step as ⟨u, hu⟩
    have cur := H r.start.val lt
    rw [if_neg (by omega)] at cur
    have input : Block 1664 (values (pending f) r.start.val) u := by rw [hu]; exact cur
    step with normalize lt input as ⟨b,hb⟩
    step as ⟨v,hv⟩
    have rhs : Block 3328 (values g r.start.val) v := by rw [hv]; exact hy _ lt _
    step with Transform.sub rhs hb (by decide) as ⟨s,hs⟩
    have ready : Lanes (Reduction.Lane 31625 (polyAdd g (polyNeg f)) r.start.val) s := by
      intro j hj
      obtain ⟨lo,up,eq⟩ := hs j hj
      refine ⟨by omega, by omega, ?_⟩
      rw [Product.readAdd _ _ _ (by omega), readNeg _ _ (by omega), ← sub_eq_add_neg]
      exact eq
    step with Reduction.block _ _ s ready as ⟨w',hw'⟩
    step as ⟨c,hc⟩
    subst c
    exact ⟨_, rfl, Product.advance H hw'⟩

end MLKEM.Equivalence.Libcrux.Inverse
