import Zswap.Equivalence.Libcrux.NTT.Inverse.InverseInner
import Zswap.Equivalence.Libcrux.NTT.Inverse.InverseWide

/-! The inverse NTT expects scaled accumulated products. Its output
still includes the factor 128/R, removed by the caller's multiplication
by 1441 in Montgomery arithmetic. -/

namespace Zswap.Equivalence.Libcrux.Inverse
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Transform (Twiddle root zeta Block Bounded values row)

theorem transform (k : Usize) (f : Poly) (x : RE)
    (hx : Binomial.Centered 8800 (Product.scalePoly f) x) :
    invert_ntt.invert_ntt_montgomery k ops x
      ⦃ r => Binomial.Centered 1664 (pending (Models.Gaudi.invntt f)) r ⦄ := by
  obtain ⟨a,b,c,d,e,l,t⟩ := phases
  let v := Product.scalePoly f
  have h0 : Binomial.Centered 8800 (stage v 1) x := by rw [start]; exact hx
  unfold invert_ntt.invert_ntt_montgomery constants.COEFFICIENTS_IN_RING_ELEMENT
  step as ⟨z0,hz⟩
  have hz0 : z0.val = 128 := by scalar_tac
  step with layer1 (layer v a (by decide)) z0 hz0 x h0 as ⟨z1,x1,hz1,h1⟩
  step with layer2 (layer v b (by decide)) z1 hz1 x1 h1 as ⟨z2,x2,hz2,h2⟩
  step with layer3 (layer v c (by decide)) z2 hz2 x2 h2 as ⟨z3,x3,hz3,h3⟩
  step with layer4 (layer v d (by decide)) z3 hz3 x3 h3 as ⟨z4,x4,hz4,h4⟩
  step with layer5 (layer v e (by decide)) z4 hz4 x4 h4 as ⟨z5,x5,hz5,h5⟩
  step with layer6 (layer v l (by decide)) z5 hz5 x5 h5 as ⟨z6,x6,hz6,h6⟩
  step with layer7 (layer v t (by decide)) z6 hz6 x6 h6 as ⟨z7,x7,hz7,h7⟩
  rw [← finish]
  apply Reduction.reduce
  intro i hi le j hj
  obtain ⟨lo,up,eq⟩ := h7 i hi le j hj
  exact ⟨by omega, by omega, eq⟩

theorem normalize {f : Poly} {i : Nat} (hi : i < 16) {a : PV}
    (h : Block 1664 (values (pending f) i) a) :
    ops.montgomery_multiply_by_constant a 1441#i16
      ⦃ r => Block 3328 (values f i) r ⦄ := by
  have tw : Twiddle ((128 : Coeff)⁻¹ * 65536) 1441#i16 := by unfold Twiddle; decide +kernel
  apply spec_mono (Transform.multiply h tw)
  intro w hw j hj
  have e := hw j hj
  have ok : i*16+j < 256 := by omega
  dsimp only [values] at e ⊢
  rw [Packing.getD _ _ ok, pending, Vector.getElem_map, mul_assoc,
    show (128*169 : Coeff)*(128⁻¹*65536) = 1 by decide +kernel, mul_one] at e
  rw [Packing.getD _ _ ok]
  exact e

end Zswap.Equivalence.Libcrux.Inverse
