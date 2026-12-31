import MLKEM.Equivalence.Libcrux.Codecs.Message.MessageWrite
import MLKEM.Equivalence.Libcrux.Codecs.Decompress

/-! Complete the one-bit message codecs and eliminate their contracts
from the encryption and decryption obligations. -/

namespace MLKEM.Equivalence.Libcrux.Message
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Quantize

theorem extend (f : Nat → U8) (pos : Nat) (xs ys : List U8)
    (len : pos + ys.length ≤ xs.length)
    (hx : ∀ k : Nat, k < pos → xs[k]! = f k)
    (hy : ∀ j < ys.length, ys[j]! = f (pos+j)) (k : Nat) (hk : k < pos+ys.length) :
    (xs.setSlice! pos ys)[k]! = f k := by
  rw [getElem!_pos _ k (by rw [List.length_setSlice!]; omega)]
  have l : (xs.take pos).length = pos := by rw [List.length_take]; omega
  have hh : min ys.length (xs.length-pos) = ys.length := by omega
  simp only [List.setSlice!, hh, List.take_length]
  rw [List.getElem_append_left (by rw [List.length_append, l]; omega)]
  by_cases h : k < pos
  · have H := hx k h
    rw [getElem!_pos xs k (by omega)] at H
    rw [List.getElem_append_left (by omega), List.getElem_take, H]
  · have H := hy (k-(xs.take pos).length) (by omega)
    rw [getElem!_pos ys _ (by omega), show pos+(k-(xs.take pos).length) = k by omega] at H
    rw [List.getElem_append_right (by omega)]
    exact H

theorem write (m : Poly) (x : RE) (hx : Binomial.Centered 1664 m x) :
    serialize.compress_then_serialize_message ops x = .ok (packSeed (encode1 m)) := by
  let f := fun j => byte ((encode1 m).getD j 0)
  let inv := fun i (a : Aeneas.Std.Array U8 32#usize) => ∀ j < 2*i, a.val[j]! = f j
  suffices serialize.compress_then_serialize_message ops x ⦃ r => inv 16 r ⦄ by
    obtain ⟨r,eq,hr⟩ := spec_imp_exists this
    refine eq.trans (congrArg Result.ok ?_)
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem (by rw [r.property, (packSeed _).property])
    intro j hj hj'
    have lt : j < 32 := by scalar_tac
    have e := hr j (by omega)
    rw [getElem!_pos r.val j hj] at e
    rw [e]
    simp [packSeed,Equivalence.Statements.pack,f,Packing.getD _ _ lt]
  unfold serialize.compress_then_serialize_message serialize.compress_then_serialize_message_loop
  refine Matrix.forRange 16#usize _ inv _ _ (by intro j hj;omega) ?_ ?_
  · intro r y _ _ hn h
    simp only [serialize.compress_then_serialize_message_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_,rfl,h⟩
  · intro r r' y lt _ hn h
    change r.start.val < 16 at lt
    simp only [serialize.compress_then_serialize_message_loop.body, hn, bind_ok]
    step as ⟨v,hv⟩
    have input : Transform.Block 1664 (Transform.values m r.start.val) v := by
      rw [hv]
      exact hx _ lt _
    step with canonical input as ⟨u,hu⟩
    step with messageBlock hu as ⟨w,hw⟩
    step with Message.pack m _ lt hw as ⟨bytes,hb⟩
    step as ⟨lo,hlo⟩
    step as ⟨stop,hstop⟩
    step as ⟨s,back,hs,ls,hback⟩
    step as ⟨src,hsrc⟩
    step as ⟨out,hout⟩
    refine ⟨_,rfl,?_⟩
    have len : bytes.val.length = 2 := bytes.property
    intro k hk
    rw [hback,hout,hsrc,hlo,Array.val_to_slice]
    exact Message.extend f (2*r.start.val) y.val bytes.val (by scalar_tac) h
      (fun j hj => hb j (by omega)) k (by omega)

end MLKEM.Equivalence.Libcrux.Message
