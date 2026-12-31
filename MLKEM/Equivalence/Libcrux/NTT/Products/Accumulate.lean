import MLKEM.Equivalence.Libcrux.NTT.Products.ProductPoly

/-! Accumulate scaled products in signed lanes, then undo the scaling,
add the error and reduce. -/

namespace MLKEM.Equivalence.Libcrux.Product
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Transform

variable {m n : Nat} {f g : Poly} {x y : RE}

theorem readAdd (f g : Poly) (k : Nat) (hk : k < 256) :
    (polyAdd f g).getD k 0 = f.getD k 0 + g.getD k 0 := by
  simp only [Packing.getD _ _ hk, polyAdd, Vector.getElem_zipWith]

theorem standard {i : Nat} (hi : i < 16) {a b : PV}
    (ha : Block m (values (scalePoly f) i) a) (hb : Block 1664 (values g i) b) :
    (do
      let v ← polynomial.to_standard_domain ops a
      let u ← ops.add v b
      ops.barrett_reduce u)
    ⦃ r => Block 1664 (values (polyAdd f g) i) r ⦄ := by
  have tw : Twiddle 65536 vector.traits.MONTGOMERY_R_SQUARED_MOD_FIELD_MODULUS := by unfold Twiddle; decide +kernel
  unfold polynomial.to_standard_domain
  step with Transform.multiply ha tw as ⟨v,hv⟩
  have hv' : Block 3328 (values f i) v := by
    intro j hj
    have e := hv j hj
    dsimp only [values] at e
    rw [readScale _ _ (by omega), scaled, mul_assoc, show (169 : Coeff)*65536 = 1 by decide,
      mul_one] at e
    exact e
  step with Transform.add hv' hb (by decide) as ⟨u,hu⟩
  apply Reduction.block (polyAdd f g) i u
  intro j hj
  obtain ⟨lo,up,eq⟩ := hu j hj
  exact ⟨by omega, by omega, by rw [readAdd _ _ _ (by omega)]; exact eq⟩

abbrev Blocks := Aeneas.Std.Array PV 16#usize
def Progress (m n : Nat) (f g : Poly) (k : Nat) (a : Blocks) : Prop :=
  ∀ j (hj : j < 16), if j < k then Block n (values g j) (row ⟨a⟩ j hj)
    else Block m (values f j) (row ⟨a⟩ j hj)

theorem initial (hx : Binomial.Centered m f x) : Progress m n f g 0 x.coefficients := by
  intro j hj
  rw [if_neg (by omega)]
  exact hx _ hj _

theorem finish {a : Blocks} (h : Progress m n f g 16 a) : Binomial.Centered n g ⟨a⟩ := by
  intro j hj _
  have e := h j hj
  rwa [if_pos hj] at e

theorem advance {a : Blocks} {i : Usize} (h : Progress m n f g i.val a)
    {v : PV} (hv : Block n (values g i.val) v) :
    Progress m n f g (i.val+1) (a.set i v) := by
  intro j hj
  simp only [row, Matrix.atSet]
  by_cases e : j = i.val
  · subst j
    simpa using hv
  · simp only [if_neg e, show j < i.val+1 ↔ j < i.val by omega]
    exact h j hj

theorem addLoop (hx : Binomial.Centered m f x) (hy : Binomial.Centered n g y)
    (bound : m+n ≤ 32767) :
    polynomial.add_to_ring_element_loop ops ⟨0#usize,16#usize⟩ x.coefficients y
      ⦃ r => Binomial.Centered (m+n) (polyAdd f g) ⟨r⟩ ⦄ := by
  unfold polynomial.add_to_ring_element_loop
  refine Matrix.forRange 16#usize _ (Progress m (m+n) f (polyAdd f g)) _ _ (initial hx) ?_ ?_
  · intro r a _ _ hn h
    simp only [polynomial.add_to_ring_element_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, finish h⟩
  · intro r r' a lt _ hn h
    change r.start.val < 16 at lt
    simp only [polynomial.add_to_ring_element_loop.body, hn, bind_ok]
    step as ⟨u,hu⟩
    step as ⟨v,hv⟩
    have cur := h r.start.val lt
    rw [if_neg (by omega)] at cur
    have hu' : Block m (values f r.start.val) u := by rw [hu]; exact cur
    have hv' : Block n (values g r.start.val) v := by rw [hv]; exact hy _ lt _
    step with Transform.add hu' hv' bound as ⟨w, hw⟩
    step as ⟨c,hc⟩
    subst c
    refine ⟨_, rfl, advance h ?_⟩
    intro j hj
    dsimp only [values]
    rw [readAdd _ _ _ (by omega)]
    exact hw j hj

theorem add (k : Usize) (hx : Binomial.Centered m f x) (hy : Binomial.Centered n g y)
    (bound : m+n ≤ 32767) :
    polynomial.PolynomialRingElement.add_to_ring_element k ops x y
      ⦃ r => Binomial.Centered (m+n) (polyAdd f g) r ⦄ := by
  unfold polynomial.PolynomialRingElement.add_to_ring_element polynomial.add_to_ring_element
  have len : Slice.len x.coefficients.to_slice = 16#usize := by scalar_tac
  simp only [lift, bind_ok, len]
  step with addLoop hx hy bound as ⟨a,ha⟩
  exact ha

theorem addError (hx : Binomial.Centered m (scalePoly f) x)
    (hy : Binomial.Centered 1664 g y) :
    polynomial.PolynomialRingElement.add_standard_error_reduce ops x y
      ⦃ r => Binomial.Centered 1664 (polyAdd f g) r ⦄ := by
  unfold polynomial.PolynomialRingElement.add_standard_error_reduce polynomial.add_standard_error_reduce
    polynomial.add_standard_error_reduce_loop polynomial.VECTORS_IN_RING_ELEMENT
  let inv := fun k (a : RE) => Progress m 1664 (scalePoly f) (polyAdd f g) k a.coefficients
  refine Matrix.forRange 16#usize _ inv _ _ (initial hx) ?_ ?_
  · intro r a _ _ hn h
    simp only [polynomial.add_standard_error_reduce_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, finish h⟩
  · intro r r' a lt _ hn h
    change r.start.val < 16 at lt
    simp only [polynomial.add_standard_error_reduce_loop.body, hn, bind_ok]
    step as ⟨u, hu⟩
    have cur := h r.start.val lt
    rw [if_neg (by omega)] at cur
    have rhs : Block 1664 (values g r.start.val) (row y r.start.val lt) := hy _ lt (by scalar_tac)
    obtain ⟨w, hw, spec⟩ := spec_imp_exists (standard lt cur rhs)
    have up := Matrix.updateAt a.coefficients r.start lt w
    have bind := congrArg (fun res : Result PV => Aeneas.Std.bind res fun v =>
      (do
        let c ← Array.update a.coefficients r.start v
        Result.ok (ControlFlow.cont (r', (⟨c⟩ : RE)) : ControlFlow (Range × RE) RE))) hw
    simp only [Aeneas.Std.bind_assoc, bind_ok, up] at bind
    simp only [hu, Matrix.readAt y.coefficients r.start lt, bind_ok]
    unfold row Matrix.atIdx at bind
    erw [bind, spec_ok]
    exact ⟨_, rfl, advance h spec⟩

end MLKEM.Equivalence.Libcrux.Product
