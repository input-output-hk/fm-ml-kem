import MLKEM.Equivalence.Libcrux.Noise.Binomial
import MLKEM.Equivalence.Libcrux.KeyGen.KeySerialize

/-! The intermediate quotient times q must fit in an I16. The stated
input range ensures this and gives a centered result for every lane. -/

namespace MLKEM.Equivalence.Libcrux.Reduction
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Models.Libcrux.vector.portable

theorem widen (x : I16) :
    Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_i32 x ⦃ r => r.val = x.val ⦄ := by
  simp only [Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_i32,
    libcrux_secrets.traits.Declassify.Blanket.declassify,
    libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok, spec_ok]
  exact BitVec.toInt_signExtend_of_le (w := 16) (v := 32) (by decide)

theorem truncate (x : I32) :
    Models.Libcrux.I32.Insts.Libcrux_secretsIntCastOps.as_i16 x ⦃ r => r.val = x.val.bmod 65536 ⦄ := by
  simp only [Models.Libcrux.I32.Insts.Libcrux_secretsIntCastOps.as_i16,
    libcrux_secrets.traits.Declassify.Blanket.declassify,
    libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok, spec_ok]
  exact BitVec.toInt_signExtend (v := 16) (w := 32) x.bv

theorem narrow (x : I32) (lo : -32768 ≤ x.val) (hi : x.val < 32768) :
    Models.Libcrux.I32.Insts.Libcrux_secretsIntCastOps.as_i16 x ⦃ r => r.val = x.val ⦄ := by
  apply spec_mono (truncate x)
  intro r hr
  rw [hr, Int.bmod_eq_of_le (by omega) (by omega)]

def barrettQ (x : Int) := (x*20159+33554432) / 67108864

theorem barrettRange (x : Int) (lo : -31625 ≤ x) (hi : x ≤ 31625) :
    -9 ≤ barrettQ x ∧ barrettQ x ≤ 9 ∧
    -1664 ≤ x - barrettQ x*3329 ∧ x - barrettQ x*3329 ≤ 1664 := by
  unfold barrettQ
  omega

theorem barrett (x : I16) (lo : -31625 ≤ x.val) (hi : x.val ≤ 31625) :
    arithmetic.barrett_reduce_element x ⦃ r => -1664 ≤ r.val ∧ r.val ≤ 1664 ∧
      (r.val : Coeff) = (x.val : Coeff) ⦄ := by
  have limits := barrettRange _ lo hi
  unfold arithmetic.barrett_reduce_element arithmetic.BARRETT_MULTIPLIER
    vector.traits.BARRETT_R vector.traits.BARRETT_SHIFT vector.traits.FIELD_MODULUS
  step with widen x as ⟨i, he⟩
  step
  step
  step
  have half : i3.val = 33554432 := by
    rw [i3_post, i2_post, show I32.size = 4294967296 by scalar_tac]
    decide
  step
  step
  have qeq : i4.val = barrettQ x.val := by
    rw [i4_post, t_post, i1_post, half, he, Int.shiftRight_eq_div_pow]
    rfl
  step with narrow i4 (by omega) (by omega) as ⟨q', hq⟩
  step as ⟨v, hv⟩
  step as ⟨r, hr⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [hr, hv, Int.cast_sub, Int.cast_mul, show ((3329 : Int) : Coeff) = 0 by decide]
  simp

theorem correct (x : I16) (lo : -3329 ≤ x.val) (hi : x.val < 3329) :
    x.val + correction x = ↑(ZMod.val (x.val : Coeff)) := by
  rw [ZMod.val_intCast]
  change x.val + correction x = x.val % 3329
  unfold correction
  split <;> omega

theorem serializable {f : Poly} {x : RE} (h : Binomial.Centered 1664 f x) :
    KeyGeneration.Representative f x := by
  intro i hi hx j hj
  obtain ⟨hl, hu, eq⟩ := h i hi hx j hj
  rw [Nat.mul_comm 16, ← eq]
  exact correct _ (by omega) (by omega)

def Lane (bound : Nat) (f : Poly) (i j : Nat) (x : I16) :=
  -(bound : Int) ≤ x.val ∧ x.val ≤ (bound : Int) ∧ (x.val : Coeff) = f.getD (i*16+j) 0

theorem block (f : Poly) (i : Nat) (v : PV) (h : Lanes (Lane 31625 f i) v) :
    ops.barrett_reduce v ⦃ r => Lanes (Lane 1664 f i) r ⦄ := by
  apply mapLanes _ _ v h (fun j r x => do
    let a ← Array.index_usize x.elements j
    let t ← arithmetic.barrett_reduce_element a
    let b ← Array.update x.elements j t
    .ok (.cont (r, ⟨b⟩)))
  intro j r x hj hp
  step as ⟨a, ha⟩
  have le : j.val < x.elements.val.length := by scalar_tac
  rw [getElem!_pos x.elements.val j.val le, ← ha] at hp
  obtain ⟨lo, hi, val⟩ := hp
  step with barrett a lo hi as ⟨t, hl, hu, he⟩
  step as ⟨b, hb⟩
  subst b
  refine ⟨_, rfl, ?_, ?_⟩
  · have good : Lane 1664 f i j.val t := ⟨hl, hu, he.trans val⟩
    rw [Array.set_val_eq]
    simpa [List.getElem?_set_self le] using good
  · intro l ne
    rw [Array.set_val_eq]
    simp_lists

theorem reduce (f : Poly) (x : RE) (h : Binomial.Centered 31625 f x) :
    polynomial.PolynomialRingElement.poly_barrett_reduce ops x
      ⦃ r => Binomial.Centered 1664 f r ⦄ := by
  let inv := fun n (v : RE) => ∀ j (hj : j < 16), ∀ e : j < v.coefficients.val.length,
    Lanes (Lane (if j < n then 1664 else 31625) f j) v.coefficients.val[j]
  unfold polynomial.PolynomialRingElement.poly_barrett_reduce polynomial.poly_barrett_reduce
    polynomial.poly_barrett_reduce_loop polynomial.VECTORS_IN_RING_ELEMENT
  refine Matrix.forRange 16#usize _ inv _ _ ?_ ?_ ?_
  · intro j hj e
    simpa using (show Lanes (Lane 31625 f j) x.coefficients.val[j] from h j hj e)
  · intro r y _ _ hn hy
    simp only [polynomial.poly_barrett_reduce_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    intro j hj e
    have H := hy j hj e
    simp [hj] at H
    exact H
  · intro r r' y lt _ hn hy
    simp only [polynomial.poly_barrett_reduce_loop.body, hn, bind_ok]
    change r.start.val < 16 at lt
    step as ⟨a, ha⟩
    have cur := hy r.start.val lt (by scalar_tac)
    simp only [lt_self_iff_false, if_false, ← ha] at cur
    step with block f _ a cur as ⟨b, hb⟩
    step as ⟨c, hc⟩
    subst c
    refine ⟨_, rfl, ?_⟩
    intro j hj e
    simp only [Array.set_val_eq, List.getElem_set]
    by_cases ne : r.start.val = j
    · subst j
      simpa using hb
    · simp only [if_neg ne, show j < r.start.val+1 ↔ j < r.start.val by omega]
      exact hy j hj _

end MLKEM.Equivalence.Libcrux.Reduction
