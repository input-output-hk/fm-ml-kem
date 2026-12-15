import Zswap.Equivalence.Libcrux.NTT.Forward.TransformMath

/-! The two coefficients in a base product have a shared inverse
Montgomery factor. Both operands may contain unreduced 12-bit values. -/

namespace Zswap.Equivalence.Libcrux.Product
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Transform

def scaled (x : Coeff) := x * 169

theorem smallProduct {m n : Nat} {x y : Coeff} {a b : I16} (ha : Bounded m x a)
    (hb : Bounded n y b) (h : m ≤ 4095 ∧ n ≤ 4095) :
    -16769025 ≤ a.val*b.val ∧ a.val*b.val ≤ 16769025 := by
  obtain ⟨al,au,_⟩ := ha
  obtain ⟨bl,bu,_⟩ := hb
  have p : 0 ≤ a.val+4095 := by omega
  have q : 0 ≤ 4095-a.val := by omega
  have r : 0 ≤ b.val+4095 := by omega
  have s : 0 ≤ 4095-b.val := by omega
  constructor
  · nlinarith [mul_nonneg p r, mul_nonneg q s]
  · nlinarith [mul_nonneg p s, mul_nonneg q r]

theorem shrink (x : I32) (lo : -33538050 ≤ x.val) (hi : x.val ≤ 33538050) :
    vector.portable.arithmetic.montgomery_reduce_element x
      ⦃ r => Bounded 2200 (scaled x.val) r ⦄ := by
  apply spec_mono (Reduction.montgomery x (by omega) (by omega))
  rintro r ⟨eq, _, _⟩
  have hf := Reduction.factorRange x.val
  have e := congrArg (fun z : Coeff => z * 169) (Reduction.scale _ _ eq)
  refine ⟨by omega, by omega, ?_⟩
  simpa only [scaled, mul_assoc, show (65536 : Coeff) * 169 = 1 by decide, mul_one] using e

def PairResult (u v : Coeff) (i : Nat) (out r : PV) : Prop :=
  Bounded 2200 (scaled u) r.elements.val[2*i]! ∧
  Bounded 2200 (scaled v) r.elements.val[2*i+1]! ∧
  ∀ j < 2*i, r.elements.val[j]! = out.elements.val[j]!

theorem bilinear (x y z w t : I16) (c : Coeff) (e : Twiddle c t)
    (r : I16) (hr : Bounded 2200 (scaled (y.val * w.val : Int)) r) :
    scaled ((x.val*z.val + r.val*t.val : Int) : Coeff) =
      scaled ((y.val : Coeff)*w.val*c + (x.val : Coeff)*z.val) := by
  have inv : (169 : Coeff) * 65536 = 1 := by decide
  simp only [Int.cast_add, Int.cast_mul, e.2.2, hr.2.2, scaled]
  calc
    _ = ((y.val : Coeff)*w.val*c*(169*65536) + x.val*z.val)*169 := by ring
    _ = _ := by rw [inv, mul_one]

theorem pairProduct {m n : Nat} {f g : Values} (a b : PV) (ha : Block m f a)
    (hb : Block n g b) (bound : m ≤ 4095 ∧ n ≤ 4095) (i : Usize) (hi : i.val < 8)
    {c : Coeff} {t : I16} (hc : Twiddle c t) (out : PV) :
    let j := 2*i.val
    let u := g j
    let v := g (j+1)
    vector.portable.ntt.ntt_multiply_binomials a b t i out
      ⦃ r => PairResult (f (j+1)*v*c + f j*u) (f j*v + f (j+1)*u) i.val out r ⦄ := by
  dsimp only
  unfold vector.portable.ntt.ntt_multiply_binomials
  step as ⟨p,hp⟩
  step as ⟨x,hx⟩
  step as ⟨z,hz⟩
  step as ⟨q,hq⟩
  step as ⟨y,hy⟩
  step as ⟨d,hd⟩
  step as ⟨w,hw⟩
  have hx' := ha p.val (by omega)
  have hy' := ha q.val (by omega)
  have hz' := hb p.val (by omega)
  have hw' := hb d.val (by omega)
  rw [getElem!_pos _ _ (by scalar_tac), ← hx, hp] at hx'
  rw [getElem!_pos _ _ (by scalar_tac), ← hy, hq, hp] at hy'
  rw [getElem!_pos _ _ (by scalar_tac), ← hz, hp] at hz'
  rw [getElem!_pos _ _ (by scalar_tac), ← hw, hd, hp] at hw'
  have xz := smallProduct hx' hz' bound
  have yw := smallProduct hy' hw' bound
  have xw := smallProduct hx' hw' bound
  have yz := smallProduct hy' hz' bound
  step with Reduction.widen x as ⟨x', ax⟩
  step with Reduction.widen z as ⟨z', az⟩
  step as ⟨u, hu⟩
  rw [ax, az] at hu
  step with Reduction.widen y as ⟨y', ay⟩
  step with Reduction.widen w as ⟨w', aw⟩
  step as ⟨v, hv⟩
  rw [ay, aw] at hv
  step with shrink v (by omega) (by omega) as ⟨r, hr⟩
  rw [hv] at hr
  have rt := smallProduct hr (show Bounded 3328 (c*65536) t from hc) (by decide)
  step with Reduction.widen r as ⟨r', ar⟩
  step with Reduction.widen t as ⟨t', at'⟩
  step as ⟨k, hk⟩
  rw [ar, at'] at hk
  step as ⟨s, hs⟩
  rw [hu, hk] at hs
  step with shrink s (by omega) (by omega) as ⟨low, hl⟩
  rw [hs, bilinear x y z w t c hc r hr, hx'.2.2, hy'.2.2, hz'.2.2, hw'.2.2] at hl
  step as ⟨b1,hb1⟩
  step as ⟨b2,hb2⟩
  step as ⟨b3,hb3⟩
  rw [hb1, hb2, ax, aw, ay, az] at hb3
  step with shrink b3 (by omega) (by omega) as ⟨high, hh⟩
  rw [hb3, Int.cast_add, Int.cast_mul, Int.cast_mul, hx'.2.2, hy'.2.2, hz'.2.2, hw'.2.2] at hh
  step as ⟨a1,ha1⟩
  step as ⟨l,hl'⟩
  step as ⟨a2,ha2⟩
  subst a2 a1
  simp only [PairResult, Array.set_val_eq, hl', hp]
  have li : 2*i.val < out.elements.val.length := by scalar_tac
  have lj : 2*i.val+1 < (out.elements.val.set (2*i.val) low).length := by simp; scalar_tac
  refine ⟨?_, ?_, ?_⟩
  · simpa [List.getElem?_set_self li] using hl
  · simpa [List.getElem?_set_self lj] using hh
  · intro j hj
    simp_lists

end Zswap.Equivalence.Libcrux.Product
