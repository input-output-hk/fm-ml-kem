import MLKEM.Equivalence.Libcrux.Codecs.Ciphertext.ReadCipher

/-! Write a polynomial in sixteen consecutive blocks, each of sixteen coefficients. -/

namespace MLKEM.Equivalence.Libcrux.Layout
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing

def encoded (w : Nat) (f : Poly) (j : Nat) : U8 :=
  octet (bits w 8 (8*j) (fun k => Models.Gaudi.compress w (f.getD k 0)))

theorem emitted {w : Nat} {size : Usize} {fn : PV → Result (Array U8 size)}
    (write : Write w fn) (pos : 0 < w) (f : Poly) (i : Nat) {v : PV}
    (hv : Quantize.Digits (fun k => Models.Gaudi.compress w (Transform.values f i k)) v) :
    fn v ⦃ r => ∀ j < 2*w, r.val[j]! = encoded w f (2*w*i+j) ⦄ := by
  apply spec_mono (write v _ hv (fun k _ => Nat.mod_lt _ (by positivity)))
  intro r h j hj
  rw [h _ hj,encoded,show 8*(2*w*i+j) = w*(i*16)+8*j by ring, offset _ pos]
  rfl

theorem canonicalDirect {f : Transform.Values} {v : PV} (hv : Transform.Block 1664 f v) :
    ops.to_unsigned_representative v ⦃ r => Quantize.Canonical f r ⦄ :=
  Quantize.canonical hv

def WriteVPoly (w : Nat) (fn : RE → Slice U8 → Result (Slice U8)) : Prop :=
  ∀ (f : Poly) (x : RE) (s : Slice U8), Binomial.Centered 1664 f x →
    s.val.length = 32*w → fn x s ⦃ r => r.val.length = 32*w ∧
      ∀ j < 32*w, r.val[j]! = encoded w f j ⦄

def WriteUPoly (w : Nat) {n : Usize} (fn : RE → Result (Array U8 n)) : Prop :=
  ∀ (f : Poly) (x : RE), Binomial.Centered 1664 f x →
    fn x ⦃ r => ∀ j < 32*w, r.val[j]! = encoded w f j ⦄

theorem encode4 :
    WriteVPoly 4 (serialize.compress_then_serialize_4 ops) := by
  intro f x s hx hs
  unfold serialize.compress_then_serialize_4 serialize.compress_then_serialize_4_loop polynomial.VECTORS_IN_RING_ELEMENT
  refine Matrix.forRange 16#usize _
    (fun i (a : Slice U8) => a.val.length = 128 ∧ ∀ j < 8*i, a.val[j]! = encoded 4 f j)
    _ _ ⟨hs, by intro j hj;omega⟩ ?_ ?_
  · intro r y _ _ hn h
    simp only [serialize.compress_then_serialize_4_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_,rfl,h⟩
  · intro r r' y lt _ hn ⟨hy,h⟩
    change r.start.val < 16 at lt
    simp only [serialize.compress_then_serialize_4_loop.body, hn, bind_ok]
    step as ⟨v,hv⟩
    have input : Transform.Block 1664 (Transform.values f r.start.val) v := by
      rw [hv]
      exact hx _ lt _
    step with Quantize.canonical input as ⟨u,hu⟩
    step with Quantize.compressBlock 4 (by decide) 4#i32 rfl hu as ⟨z,hz⟩
    step with emitted writeBlock4 (by decide) f r.start.val hz as ⟨bytes,hb⟩
    step as ⟨lo,hlo⟩
    step as ⟨stop,hstop⟩
    step as ⟨s',back,hs',ls,hback⟩
    step as ⟨src,hsrc⟩
    step as ⟨out,hout⟩
    refine ⟨_,rfl,?_,?_⟩
    · rw [hback, Slice.setSlice!_val, List.length_setSlice!]
      exact hy
    have size : bytes.val.length = 8 := bytes.property
    intro k hk
    rw [hback,hout,hsrc,hlo,Array.val_to_slice,Slice.setSlice!_val]
    exact Message.extend (encoded 4 f) (8*r.start.val) y.val bytes.val (by scalar_tac) h
      (fun j hj => hb j (by omega)) k (by omega)

theorem encode5 :
    WriteVPoly 5 (serialize.compress_then_serialize_5 ops) := by
  intro f x s hx hs
  unfold serialize.compress_then_serialize_5 serialize.compress_then_serialize_5_loop polynomial.VECTORS_IN_RING_ELEMENT
  refine Matrix.forRange 16#usize _
    (fun i (a : Slice U8) => a.val.length = 160 ∧ ∀ j < 10*i, a.val[j]! = encoded 5 f j)
    _ _ ⟨hs, by intro j hj;omega⟩ ?_ ?_
  · intro r y _ _ hn h
    simp only [serialize.compress_then_serialize_5_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_,rfl,h⟩
  · intro r r' y lt _ hn ⟨hy,h⟩
    change r.start.val < 16 at lt
    simp only [serialize.compress_then_serialize_5_loop.body, hn, bind_ok]
    step as ⟨v,hv⟩
    have input : Transform.Block 1664 (Transform.values f r.start.val) v := by
      rw [hv]
      exact hx _ lt _
    step with canonicalDirect input as ⟨u,hu⟩
    step with Quantize.compressBlock 5 (by decide) 5#i32 rfl hu as ⟨z,hz⟩
    step with emitted writeBlock5 (by decide) f r.start.val hz as ⟨bytes,hb⟩
    step as ⟨lo,hlo⟩
    step as ⟨stop,hstop⟩
    step as ⟨s',back,hs',ls,hback⟩
    step as ⟨src,hsrc⟩
    step as ⟨out,hout⟩
    refine ⟨_,rfl,?_,?_⟩
    · rw [hback, Slice.setSlice!_val, List.length_setSlice!]
      exact hy
    have size : bytes.val.length = 10 := bytes.property
    intro k hk
    rw [hback,hout,hsrc,hlo,Array.val_to_slice,Slice.setSlice!_val]
    exact Message.extend (encoded 5 f) (10*r.start.val) y.val bytes.val (by scalar_tac) h
      (fun j hj => hb j (by omega)) k (by omega)

theorem encode10 (n : Usize) (len : n.val = 320) :
    WriteUPoly 10 (serialize.compress_then_serialize_10 n ops) := by
  intro f x hx
  unfold serialize.compress_then_serialize_10 serialize.compress_then_serialize_10_loop polynomial.VECTORS_IN_RING_ELEMENT
  refine Matrix.forRange 16#usize _
    (fun i (a : Array U8 n) => ∀ j < 20*i, a.val[j]! = encoded 10 f j)
    _ _ (by intro j hj;omega) ?_ ?_
  · intro r y _ _ hn h
    simp only [serialize.compress_then_serialize_10_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_,rfl,h⟩
  · intro r r' y lt _ hn h
    change r.start.val < 16 at lt
    simp only [serialize.compress_then_serialize_10_loop.body, hn, bind_ok]
    step as ⟨v,hv⟩
    have input : Transform.Block 1664 (Transform.values f r.start.val) v := by
      rw [hv]
      exact hx _ lt _
    step with Quantize.canonical input as ⟨u,hu⟩
    step with Quantize.compressBlock 10 (by decide) 10#i32 rfl hu as ⟨z,hz⟩
    step with emitted writeBlock10 (by decide) f r.start.val hz as ⟨bytes,hb⟩
    step as ⟨lo,hlo⟩
    step as ⟨stop,hstop⟩
    step as ⟨s',back,hs',ls,hback⟩
    step as ⟨src,hsrc⟩
    step as ⟨out,hout⟩
    refine ⟨_,rfl,?_⟩
    have size : bytes.val.length = 20 := bytes.property
    intro k hk
    rw [hback,hout,hsrc,hlo,Array.val_to_slice]
    exact Message.extend (encoded 10 f) (20*r.start.val) y.val bytes.val (by scalar_tac) h
      (fun j hj => hb j (by omega)) k (by omega)

theorem encode11 (n : Usize) (len : n.val = 352) :
    WriteUPoly 11 (serialize.compress_then_serialize_11 n ops) := by
  intro f x hx
  unfold serialize.compress_then_serialize_11 serialize.compress_then_serialize_11_loop polynomial.VECTORS_IN_RING_ELEMENT
  refine Matrix.forRange 16#usize _
    (fun i (a : Array U8 n) => ∀ j < 22*i, a.val[j]! = encoded 11 f j)
    _ _ (by intro j hj;omega) ?_ ?_
  · intro r y _ _ hn h
    simp only [serialize.compress_then_serialize_11_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_,rfl,h⟩
  · intro r r' y lt _ hn h
    change r.start.val < 16 at lt
    simp only [serialize.compress_then_serialize_11_loop.body, hn, bind_ok]
    step as ⟨v,hv⟩
    have input : Transform.Block 1664 (Transform.values f r.start.val) v := by
      rw [hv]
      exact hx _ lt _
    step with canonicalDirect input as ⟨u,hu⟩
    step with Quantize.compressBlock 11 (by decide) 11#i32 rfl hu as ⟨z,hz⟩
    step with emitted writeBlock11 (by decide) f r.start.val hz as ⟨bytes,hb⟩
    step as ⟨lo,hlo⟩
    step as ⟨stop,hstop⟩
    step as ⟨s',back,hs',ls,hback⟩
    step as ⟨src,hsrc⟩
    step as ⟨out,hout⟩
    refine ⟨_,rfl,?_⟩
    have size : bytes.val.length = 22 := bytes.property
    intro k hk
    rw [hback,hout,hsrc,hlo,Array.val_to_slice]
    exact Message.extend (encoded 11 f) (22*r.start.val) y.val bytes.val (by scalar_tac) h
      (fun j hj => hb j (by omega)) k (by omega)

end MLKEM.Equivalence.Libcrux.Layout
