import MLKEM.Equivalence.Libcrux.Codecs.Keys.Decode

/-! Refine serialization by growing a prefix that matches the pure
re-encoding byte for byte. The final slice write appends the original seed. -/

namespace MLKEM.Equivalence.Libcrux.Portable
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Packing
variable [Params]

theorem extend (b : PKVec) (off pos : Nat) (xs ys : List U8)
    (len : pos + ys.length ≤ xs.length)
    (hx : ∀ k : Nat, k < pos → xs[k]!.val = output b (off+k))
    (hy : Writes b (off+pos) ys) (k : Nat) (hk : k < pos+ys.length) :
    (xs.setSlice! pos ys)[k]!.val = output b (off+k) := by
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
    rw [getElem!_pos ys _ (by omega), show off+pos+(k-(xs.take pos).length) = off+k by omega] at H
    rw [List.getElem_append_right (by omega)]
    exact H

abbrev Buffer := Aeneas.Std.Array U8 384#usize

def SignedRing (b : PKVec) (i : Nat) (x : RE) : Prop :=
  Filled (fun j => Lanes (fun k => Signed b (16*(16*i+j)+k))) 16 x.coefficients.val

theorem RingOk.signed {b : PKVec} {i : Nat} {x : RE} (h : RingOk b i x) : SignedRing b i x :=
  fun j hj hj' k hk => (h j hj hj' k hk).signed

theorem writeSignedRing (b : PKVec) (i : Nat) (hi : i < kvec) (re : RE) (hr : SignedRing b i re) :
    serialize.serialize_uncompressed_ring_element ops re ⦃ r => Writes b (384*i) r.val ⦄ := by
  let f : Usize → Range → Buffer → Result (Flow Buffer) :=
    fun j r x => do
      let t ← Array.index_usize re.coefficients j
      let v ← serialize.to_unsigned_field_modulus ops t
      let bytes ← ops.serialize_12 v
      let lo ← 24#usize * j
      let stop ← lo + 24#usize
      let (s, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeUsizeSlice U8)) x { start := lo, «end» := stop }
      let src ← lift (Array.to_slice bytes)
      let out ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s src
      .ok (.cont (r, back out))
  apply spec_mono (sweep 16 (fun j (x : Buffer) => ∀ k : Nat, k < 24*j →
      x.val[k]!.val = output b (384*i+k)) f (Array.repeat 384#usize 0#u8)
    polynomial.VECTORS_IN_RING_ELEMENT (by unfold polynomial.VECTORS_IN_RING_ELEMENT; scalar_tac)
    (by intro j hj; omega) ?_)
  · intro y hy k hk
    exact hy k (by scalar_tac)
  · intro j r x hj hx
    unfold f
    step as ⟨t,ht⟩
    have H := hr j.val hj (by scalar_tac)
    rw [← ht] at H
    unfold serialize.to_unsigned_field_modulus
    step with signedToUnsigned b _ t H as ⟨v,hv⟩
    step with encodeBlock b _ (by omega) v hv as ⟨bytes,hb⟩
    step*
    refine ⟨_,rfl,?_⟩
    rw [s_post2, out_post, src_post, Array.val_to_slice, lo_post]
    have hl : bytes.val.length = 24 := by scalar_tac
    rw [show 24*(16*i+j.val) = 384*i + 24*j.val by omega] at hb
    intro k hk
    exact extend b (384*i) (24*j.val) x.val bytes.val (by scalar_tac) hx hb k (by omega)

abbrev Rings := core.slice.iter.Iter RE
abbrev ringsIt := core.iter.traits.iterator.IteratorSliceIter RE

theorem writeSignedVec (b : PKVec) (k : Usize) (hk : k.val = kvec) (key : Aeneas.Std.Array RE k)
    (hkey : Filled (SignedRing b) kvec key.val) (out : Slice U8) (hl : out.val.length = 384*kvec) :
    ind_cpa.serialize_vector ops key out ⦃ r => r.val.length = 384*kvec ∧ Writes b 0 r.val ⦄ := by
  let f : Usize → RE → Enum Rings → Slice U8 → Result (EnumFlow Rings (Slice U8)) :=
    fun i re r x => do
      let w ← constants.BYTES_PER_RING_ELEMENT
      let lo ← i * w
      let j ← i + 1#usize
      let stop ← j * w
      let (s, back) ← core.slice.index.Slice.index_mut
        (core.slice.index.SliceIndexRangeUsizeSlice U8) x { start := lo, «end» := stop }
      let a ← serialize.serialize_uncompressed_ring_element ops re
      let src ← lift (Array.to_slice a)
      let dest ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s src
      .ok (.cont (r, back dest))
  have eq : (fun (u,x) => ind_cpa.serialize_vector_loop.body ops u x) = each ringsIt f := by
    funext ⟨u,x⟩
    unfold ind_cpa.serialize_vector_loop.body each
    dsimp only
    congr 1
    funext ⟨o,r⟩
    rcases o with _ | ⟨j,t⟩ <;> rfl
  simp only [ind_cpa.serialize_vector,
    SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  change ind_cpa.serialize_vector_loop ops ⟨⟨key.to_slice,0⟩,0#usize⟩ out ⦃ r =>
    r.val.length = 384*kvec ∧ Writes b 0 r.val ⦄
  unfold ind_cpa.serialize_vector_loop
  rw [eq]
  have bound := rank
  apply spec_mono (enumerate ringsIt kvec (by omega)
    (fun i t => t.slice = key.to_slice ∧ t.i = i) (SignedRing b) ?_ ?_ ⟨key.to_slice,0⟩ ⟨rfl,rfl⟩
    (fun i (x : Slice U8) => x.val.length = 384*kvec ∧
      ∀ j : Nat, j < 384*i → x.val[j]!.val = output b (0+j)) out ⟨hl, by intro j hj; omega⟩ f ?_)
  · intro y hy
    exact ⟨hy.1, fun j hj => hy.2 j (by rw [← hy.1]; exact hj)⟩
  · rintro i ⟨s,j⟩ hi ⟨hs,hj⟩
    change s = _ at hs
    change j = _ at hj
    subst s j
    have h : i < key.to_slice.len.val := by rw [Slice.len_val, Array.length_to_slice, hk]; exact hi
    have h' : i < key.val.length := by rw [key.property, hk]; exact hi
    refine ⟨key.val[i], ⟨key.to_slice, i+1⟩, ?_, hkey i hi h', rfl, rfl⟩
    change core.slice.iter.IteratorSliceIter.next _ = _
    unfold core.slice.iter.IteratorSliceIter.next
    rw [dif_pos h]
    simp only
    congr 2
    exact congrArg some (getElem_congr_coll (i := i) (w := by simp [hk, hi]) (Array.val_to_slice key))
  · rintro ⟨s,j⟩ ⟨hs,hj⟩
    change s = _ at hs
    change j = _ at hj
    subst s j
    refine ⟨⟨key.to_slice,kvec⟩, ?_⟩
    change core.slice.iter.IteratorSliceIter.next _ = _
    unfold core.slice.iter.IteratorSliceIter.next
    rw [dif_neg (by simp [hk])]
  · rintro i re r x hi hr ⟨hx,hp⟩
    unfold f
    step with bytesPer as ⟨w, hw⟩
    step as ⟨lo,hlo⟩
    step as ⟨j,hj⟩
    step as ⟨stop,hstop⟩
    step as ⟨s,back,hs,ls,hback⟩
    step with writeSignedRing b _ hi re hr as ⟨a,ha⟩
    rw [hw, Nat.mul_comm] at hlo hstop
    step as ⟨src,hsrc⟩
    have size : s.length = src.length := by
      rw [hsrc, Array.length_to_slice]
      scalar_tac
    step as ⟨dest,hd⟩
    refine ⟨_,rfl,?_⟩
    rw [hback,hd,hsrc,Array.val_to_slice,hlo, Slice.setSlice!_val]
    have l : a.val.length = 384 := by scalar_tac
    constructor
    · rw [List.length_setSlice!, hx]
    · intro m hm
      exact extend b 0 (384*i.val) x.val a.val (by omega) hp (by simpa using ha) m (by omega)

theorem writtenBytes (b : PKVec) (ys : List U8) (hl : ys.length = 384*kvec)
    (hy : Writes b 0 ys) : ys = (encode12Vec (decode12Vec b)).toList.map byte := by
  apply List.ext_getElem (by simp [hl])
  intro i hi _
  have h := hy i hi
  rw [getElem!_pos ys i hi, Nat.zero_add, output, Packing.getD _ _ (by omega)] at h
  rw [List.getElem_map, Vector.getElem_toList, UScalar.eq_equiv]
  exact h

theorem writeSignedKey (b : PKVec) (k n : Usize) (hk : k.val = kvec) (hn : n.val = 384*kvec+32)
    (key : Aeneas.Std.Array RE k) (hkey : Filled (SignedRing b) kvec key.val)
    (seed : Slice U8) (hl : seed.val.length = 32) :
    ind_cpa.serialize_public_key n ops key seed ⦃ r =>
      r.val = (encode12Vec (decode12Vec b)).toList.map byte ++ seed.val ⦄ := by
  unfold ind_cpa.serialize_public_key ind_cpa.serialize_public_key_mut
  have bound := rank
  step with ranked k (by omega) as ⟨len, hlen⟩
  rw [hk] at hlen
  step as ⟨s,back,hs,ls,hback⟩
  step with writeSignedVec b k hk key hkey s (by simpa [hlen] using ls) as ⟨ys,ly,hy⟩
  step*
  rw [s2_post2, s3_post, hback, ← writtenBytes b ys.val ly hy]
  generalize he : (Array.repeat n 0#u8).val = xs
  have lx : xs.length = n.val := by rw [← he]; exact (Array.repeat n 0#u8).property
  have take : (xs.setSlice! 0 ys.val).take len.val = ys.val := by
    have le : ys.val.length ≤ xs.length - 0 := by omega
    simp only [List.setSlice!, min_eq_left le, List.take_length, List.take_zero, List.nil_append]
    rw [show len.val = ys.val.length by omega, List.take_left]
  have eq : seed.val.length = (xs.setSlice! 0 ys.val).length - len.val := by
    rw [List.length_setSlice!]
    omega
  have splice (zs : List U8) (hz : seed.val.length = zs.length - len.val)
      (h : zs.take len.val = ys.val) : zs.setSlice! len.val seed.val = ys.val ++ seed.val := by
    simp only [List.setSlice!, min_eq_left hz.le, h, List.take_length,
      List.drop_eq_nil_of_le (show zs.length ≤ len.val+seed.val.length by omega), List.append_nil]
  exact splice _ eq take

theorem writeRing (b : PKVec) (i : Nat) (hi : i < kvec) (re : RE) (hr : RingOk b i re) :
    serialize.serialize_uncompressed_ring_element ops re ⦃ r => Writes b (384*i) r.val ⦄ := by
  exact writeSignedRing b i hi re hr.signed

theorem writeVec (b : PKVec) (k : Usize) (hk : k.val = kvec) (key : Aeneas.Std.Array RE k)
    (hkey : Filled (RingOk b) kvec key.val) (out : Slice U8) (hl : out.val.length = 384*kvec) :
    ind_cpa.serialize_vector ops key out ⦃ r => r.val.length = 384*kvec ∧ Writes b 0 r.val ⦄ := by
  exact writeSignedVec b k hk key (fun j hj hj' => (hkey j hj hj').signed) out hl

theorem writeKey (b : PKVec) (k n : Usize) (hk : k.val = kvec) (hn : n.val = 384*kvec+32)
    (key : Aeneas.Std.Array RE k) (hkey : Filled (RingOk b) kvec key.val)
    (seed : Slice U8) (hl : seed.val.length = 32) :
    ind_cpa.serialize_public_key n ops key seed ⦃ r =>
      r.val = (encode12Vec (decode12Vec b)).toList.map byte ++ seed.val ⦄ := by
  exact writeSignedKey b k n hk hn key (fun j hj hj' => (hkey j hj hj').signed) seed hl

end MLKEM.Equivalence.Libcrux.Portable
