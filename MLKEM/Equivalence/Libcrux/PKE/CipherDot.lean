import MLKEM.Equivalence.Libcrux.NTT.Inverse.InverseOutput
import MLKEM.Equivalence.Libcrux.KeyGen.Compute
import MLKEM.Equivalence.Libcrux.NTT.Forward.VectorU

/-! The second ciphertext component and message recovery use the
same dot product. The former reads canonical coefficients while the
latter accepts unreduced 12-bit secret coefficients. -/

namespace MLKEM.Equivalence.Libcrux.Cipher
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Matrix (K rankEq atIdx Mat)
open Product (Vec)
variable [Params]

theorem raw (b : PKVec) (x : Vec) (hx : Decapsulation.SecretRep b x) :
    Noise.VecRep (Binomial.Centered 4095) (decode12Vec b) x := by
  intro i
  have hi : i.val < kvec := by rw [← rankEq]; exact i.isLt
  have hi' : i.val < x.val.length := by rw [x.property]; exact i.isLt
  intro j hj hj' k hk
  obtain ⟨lo,up,eq⟩ := hx i.val hi hi' j hj hj' k hk
  have hidx : 16*(16*i.val+j)+k = 256*i.val+(j*16+k) := by omega
  have bound : 256*i.val+(j*16+k) < 256*kvec := by omega
  rw [hidx, Packing.digit, Packing.getD _ _ bound, Packing.coeffs, Vector.getElem_ofFn] at eq
  simp only [show (256*i.val+(j*16+k))/256 = i.val by omega,
    show (256*i.val+(j*16+k))%256 = j*16+k by omega, Packing.getD _ _ hi] at eq
  unfold atIdx
  refine ⟨by omega, by omega, ?_⟩
  rw [← Int.toNat_of_nonneg lo, Int.cast_natCast]
  apply ZMod.val_injective
  rw [ZMod.val_natCast]
  exact eq

theorem limit {f : Poly} {x : RE} (h : Binomial.Centered (K.val*2200) (Product.scalePoly f) x) :
    Binomial.Centered 8800 (Product.scalePoly f) x := by
  have le : K.val ≤ 4 := by rw [rankEq]; exact rank
  intro i hi hlen j hj
  obtain ⟨lo,up,eq⟩ := h i hi hlen j hj
  exact ⟨by omega, by omega, eq⟩

theorem dot {m : Nat} (hm : m ≤ 4095) {s u : PolyVec} {a b : Vec}
    (hs : Noise.VecRep (Binomial.Centered m) s a)
    (hu : Noise.VecRep (Binomial.Centered 1664) u b) :
    matrix.compute_message_loop ops ⟨0#usize,K⟩ a b zeroRE zeroRE
      ⦃ r => Binomial.Centered 8800 (Product.scalePoly (nttDotp s u)) r.1 ⦄ := by
  let inv := fun j (p : RE × RE) => Binomial.Centered (j*2200)
    (Product.scalePoly (Product.dot s u j)) p.1
  unfold matrix.compute_message_loop
  refine Matrix.forRange K _ inv _ _ (Product.zero s u) ?_ ?_
  · intro r p _ _ hn h
    simp only [matrix.compute_message_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    unfold inv at h
    rw [Product.dotEnd] at h
    exact ⟨_,rfl,limit h⟩
  · rintro r r' ⟨sum,prod⟩ lt _ hn h
    have le : r.start.val < kvec := by rwa [← rankEq]
    have up := rank
    simp only [matrix.compute_message_loop.body, hn, bind_ok]
    step as ⟨x,hx⟩
    step as ⟨y,hy⟩
    have hx' : x = atIdx a ⟨r.start.val, lt⟩ := hx
    have hy' : y = atIdx b ⟨r.start.val, lt⟩ := hy
    rw [hx',hy']
    step with Product.product (hs ⟨_,lt⟩) (hu ⟨_,lt⟩) ⟨hm,by decide⟩ as ⟨p,hp⟩
    step with Product.add K h hp (by omega) as ⟨v,hv⟩
    refine ⟨_,rfl,?_⟩
    unfold inv
    rw [Product.dotNext _ _ _ le, Nat.succ_mul, ← Product.scaleAdd]
    exact hv

theorem recover (b : PKVec) {s : Vec} (hs : Decapsulation.SecretRep b s)
    {u : PolyVec} {a : Vec} (hu : Noise.VecRep (Binomial.Centered 1664) u a)
    {v : Poly} {y : RE} (hv : Binomial.Centered 3328 v y) :
    matrix.compute_message ops y s a ⦃ r => Binomial.Centered 1664
      (polyAdd v (polyNeg (invntt (nttDotp (decode12Vec b) u)))) r ⦄ := by
  unfold matrix.compute_message
  rw [Portable.zero, bind_ok]
  step with dot (by decide) (raw b s hs) hu as ⟨w,p,hw⟩
  obtain ⟨clean, eq⟩ := KeyGeneration.wipePoly p
  change polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize.zeroize ops p = .ok clean at eq
  rw [eq, bind_ok]
  step with Inverse.transform K _ w hw as ⟨t,ht⟩
  exact Inverse.subtract ht hv

theorem second {s u : PolyVec} {a b : Vec} (hs : Noise.VecRep Matrix.Rep s a)
    (hu : Noise.VecRep (Binomial.Centered 1664) u b)
    {e m : Poly} {x y : RE} (he : Binomial.Centered 2 e x) (hm : Binomial.Centered 3328 m y) :
    matrix.compute_ring_element_v ops a b x y ⦃ r => Binomial.Centered 1664
      (polyAdd (polyAdd (invntt (nttDotp s u)) e) m) r ⦄ := by
  have canon : Noise.VecRep (Binomial.Centered 3328) s a := fun j => Product.canonical (hs j)
  have run := dot (by decide) canon hu
  unfold matrix.compute_ring_element_v
  rw [Portable.zero, bind_ok]
  have same : matrix.compute_ring_element_v_loop ops ⟨0#usize,K⟩ a b zeroRE zeroRE =
      matrix.compute_message_loop ops ⟨0#usize,K⟩ a b zeroRE zeroRE := rfl
  rw [same]
  step with run as ⟨w,p,hw⟩
  obtain ⟨clean, eq⟩ := KeyGeneration.wipePoly p
  change polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize.zeroize ops p = .ok clean at eq
  rw [eq, bind_ok]
  step with Inverse.transform K _ w hw as ⟨t,ht⟩
  exact Inverse.messageError ht he hm

end MLKEM.Equivalence.Libcrux.Cipher
