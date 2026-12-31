import MLKEM.Equivalence.Libcrux.NTT.Products.BaseProduct

/-! The table entry for group i and its negation are the two
multipliers for the adjacent quadratic factors of the NTT. -/

namespace MLKEM.Equivalence.Libcrux.Product
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Transform

def scalePoly (f : Poly) : Poly := f.map scaled

theorem readScale (f : Poly) (i : Nat) (hi : i < 256) :
    (scalePoly f).getD i 0 = scaled (f.getD i 0) := by
  rw [Packing.getD _ _ hi, scalePoly, Vector.getElem_map, Packing.getD _ _ hi]

theorem readMul (f g : Poly) (k i : Nat) (hk : k < 16) (hi : i < 8) :
    let a := values f k
    let b := values g k
    let j := 2*i
    let z := weight 2 (k*8+i)
    let w := values (scalePoly (basemul f g)) k
    w j = scaled (a (j+1)*b (j+1)*z + a j*b j) ∧
    w (j+1) = scaled (a j*b (j+1) + a (j+1)*b j) := by
  dsimp only [values]
  have lt : k*16+2*i < 256 := by omega
  have lt' : k*16+(2*i+1) < 256 := by omega
  rw [readScale _ _ lt, readScale _ _ lt', Packing.getD (basemul f g) _ lt, Packing.getD (basemul f g) _ lt']
  simp only [basemul, Vector.getElem_ofFn, cmplxMul, weight,
    show (k*16+2*i)/2 = k*8+i by omega, show (k*16+(2*i+1))/2 = k*8+i by omega,
    show (k*16+2*i)%2 = 0 by omega, show (k*16+(2*i+1))%2 = 1 by omega,
    show 2*(k*8+i) = k*16+2*i by omega, Nat.add_assoc,
    show 2/2 + 2*br (k*8+i) = 2*br (k*8+i) + 1 by omega]
  simp

def Prefix (f : Poly) (k i : Nat) (v : PV) : Prop :=
  ∀ j < 2*i, Bounded 2200 (values f k j) v.elements.val[j]!

variable {f g : Poly} {k m n : Nat} {a b : PV}

theorem extend (ha : Block m (values f k) a) (hb : Block n (values g k) b) (bound : m ≤ 4095 ∧ n ≤ 4095)
    (hk : k < 16) (i : Usize) (hi : i.val < 8)
    {t : I16} (hc : Twiddle (weight 2 (k*8+i.val)) t)
    {out : PV} (ho : Prefix (scalePoly (basemul f g)) k i.val out) :
    vector.portable.ntt.ntt_multiply_binomials a b t i out
      ⦃ r => Prefix (scalePoly (basemul f g)) k (i.val+1) r ⦄ := by
  step with pairProduct a b ha hb bound i hi hc out as ⟨v,hv⟩
  obtain ⟨x,y,h⟩ := hv
  obtain ⟨lo,up⟩ := readMul f g k i.val hk hi
  intro j hj
  by_cases lt : j < 2*i.val
  · rw [h j lt]
    exact ho j lt
  rcases show j = 2*i.val ∨ j = 2*i.val+1 by omega with rfl|rfl
  · rw [lo]
    exact x
  · rw [up]
    exact y

theorem signed {c : I16} (h : Twiddle (root (64+(4*k+n))) c)
    (hi : 4*k+n < 64) :
    Twiddle (weight 2 (k*8+2*n)) c ∧
      (-. c) ⦃ d => Twiddle (weight 2 (k*8+(2*n+1))) d ⦄ := by
  have ⟨a,b,_⟩ := roots.2.2.2.2.2.2 ⟨4*k+n, hi⟩
  dsimp only at a b
  rw [show k*8+2*n = 2*(4*k+n) by omega, show k*8+(2*n+1) = 2*(4*k+n)+1 by omega, a, b]
  refine ⟨h, ?_⟩
  obtain ⟨lo,up,eq⟩ := h
  step as ⟨d,hd⟩
  exact ⟨by omega, by omega, by rw [hd, Int.cast_neg, eq, neg_mul]⟩

theorem block (ha : Block m (values f k) a) (hb : Block n (values g k) b) (bound : m ≤ 4095 ∧ n ≤ 4095)
    (hk : k < 16) {c0 c1 c2 c3 : I16}
    (h0 : Twiddle (root (64+(4*k+0))) c0)
    (h1 : Twiddle (root (64+(4*k+1))) c1)
    (h2 : Twiddle (root (64+(4*k+2))) c2)
    (h3 : Twiddle (root (64+(4*k+3))) c3) :
    ops.ntt_multiply a b c0 c1 c2 c3
      ⦃ r => Block 2200 (values (scalePoly (basemul f g)) k) r ⦄ := by
  change vector.portable.ntt.ntt_multiply a b c0 c1 c2 c3 ⦃ _ ⦄
  have zero : vector.portable.vector_type.zero =
      Result.ok (⟨Array.repeat 16#usize 0#i16⟩ : PV) := Portable.zeroVector
  simp only [vector.portable.ntt.ntt_multiply, zero,
    libcrux_secrets.traits.Classify.Blanket.classify, bind_ok]
  obtain ⟨z0, neg0⟩ := signed h0 (by omega)
  step with neg0 as ⟨d0, z1⟩
  obtain ⟨z2, neg1⟩ := signed h1 (by omega)
  step with neg1 as ⟨d1, z3⟩
  obtain ⟨z4, neg2⟩ := signed h2 (by omega)
  step with neg2 as ⟨d2, z5⟩
  obtain ⟨z6, neg3⟩ := signed h3 (by omega)
  step with neg3 as ⟨d3, z7⟩
  have p0 : Prefix (scalePoly (basemul f g)) k 0 ⟨Array.repeat 16#usize 0#i16⟩ := by
    intro j hj
    omega
  step with extend ha hb bound hk 0#usize (by decide) z0 p0 as ⟨v1, p1⟩
  step with extend ha hb bound hk 1#usize (by decide) z1 p1 as ⟨v2, p2⟩
  step with extend ha hb bound hk 2#usize (by decide) z2 p2 as ⟨v3, p3⟩
  step with extend ha hb bound hk 3#usize (by decide) z3 p3 as ⟨v4, p4⟩
  step with extend ha hb bound hk 4#usize (by decide) z4 p4 as ⟨v5, p5⟩
  step with extend ha hb bound hk 5#usize (by decide) z5 p5 as ⟨v6, p6⟩
  step with extend ha hb bound hk 6#usize (by decide) z6 p6 as ⟨v7, p7⟩
  step with extend ha hb bound hk 7#usize (by decide) z7 p7 as ⟨v8, p8⟩
  exact p8

end MLKEM.Equivalence.Libcrux.Product
