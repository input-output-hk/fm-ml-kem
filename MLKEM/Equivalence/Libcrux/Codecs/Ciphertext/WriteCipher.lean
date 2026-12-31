import MLKEM.Equivalence.Libcrux.Codecs.Ciphertext.WritePoly

/-! Relate Rust's polynomial-at-a-time ciphertext layout to the single
bit stream in the pure encoding of a vector. -/

namespace MLKEM.Equivalence.Libcrux.Layout
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing

open Matrix (K atIdx rankEq Iter arrayIt)
open Encryption (sizes)
variable [p : Params]

theorem emitV : WriteVPoly dv (serialize.compress_then_serialize_ring_element_v K sizes.v sizes.c2 ops) := by
  have v4 : UScalar.cast .U32 4#usize = 4#u32 := by scalar_tac
  have v5 : UScalar.cast .U32 5#usize = 5#u32 := by scalar_tac
  rcases p with ⟨_ | _ | _⟩ <;> intro f x s hx hs <;>
    simp only [serialize.compress_then_serialize_ring_element_v,sizes,lift,bind_ok,v4,v5]
  · exact encode4 f x s hx hs
  · exact encode4 f x s hx hs
  · exact encode5 f x s hx hs

theorem emitU : WriteUPoly du (serialize.compress_then_serialize_ring_element_u sizes.u sizes.block ops) := by
  have v10 : UScalar.cast .U32 10#usize = 10#u32 := by scalar_tac
  have v11 : UScalar.cast .U32 11#usize = 11#u32 := by scalar_tac
  rcases p with ⟨_ | _ | _⟩ <;> intro f x hx <;>
    simp only [serialize.compress_then_serialize_ring_element_u,sizes,lift,bind_ok,v10,v11]
  · exact encode10 _ rfl f x hx
  · exact encode10 _ rfl f x hx
  · exact encode11 _ rfl f x hx

theorem writeV (v : Poly) (x : RE) (s : Slice U8)
    (hx : Binomial.Centered 1664 v x) (hs : s.val.length = 32*dv) :
    ∃ t, serialize.compress_then_serialize_ring_element_v K sizes.v sizes.c2 ops x s = .ok t ∧
      t.val = (encodeV v).toList.map byte := by
  obtain ⟨t,eq,len,h⟩ := spec_imp_exists (emitV v x s hx hs)
  refine ⟨t,eq,List.ext_getElem (by simp [len]) ?_⟩
  intro j hj _
  have lt : j < 32*dv := by omega
  have e := h j lt
  rw [getElem!_pos t.val j hj] at e
  simp only [e,List.getElem_map,Vector.getElem_toList,encodeV,byteEncode,Vector.getElem_ofFn]
  change encoded dv v j = octet (bits dv 8 (8*j) (fun k => (v.map (Models.Gaudi.compress dv)).getD k 0))
  apply congrArg octet
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have := List.mem_range.mp hk
  have bound : (8*j+k)/dv < 256 := by
    rcases widths with ⟨_,hd⟩ | ⟨_,hd⟩ <;> rw [hd] at lt ⊢ <;> omega
  simp only [Packing.getD _ _ bound, Vector.getElem_map]

def vecByte (u : PolyVec) (j : Nat) := byte ((encodeU u).getD j 0)

theorem atU (u : PolyVec) (i : Nat) (hi : i < kvec) (j : Nat) (hj : j < 32*du) :
    vecByte u (32*du*i+j) = encoded du u[i] j := by
  have lt : 32*du*i+j < 32*du*kvec := by
    have := Nat.mul_le_mul_left (32*du) hi
    rw [Nat.mul_succ] at this
    omega
  let xs : Vector Nat (256*kvec) := Vector.ofFn fun a =>
    Models.Gaudi.compress du ((u.getD (a.val/256) zeroPoly).getD (a.val%256) 0)
  rw [vecByte,Packing.getD _ _ lt,encodeU,encodeVec,byteEncode,Vector.getElem_ofFn]
  change octet (bits du 8 (8*(32*du*i+j)) (fun k => xs.getD k 0)) = _
  rw [show 8*(32*du*i+j) = du*(256*i)+8*j by ring,offset _ (by have := widths; omega),encoded]
  apply congrArg octet
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have := List.mem_range.mp hk
  have bound : (8*j+k)/du < 256 := by
    rcases widths with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h] at hj ⊢ <;> omega
  have le : 256*i+(8*j+k)/du < 256*kvec := by omega
  simp only [Packing.getD _ _ le, xs, Vector.getElem_ofFn, Nat.mul_add_div (by decide : 0 < 256),
    Nat.div_eq_of_lt bound,Nat.add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt bound,Packing.getD _ _ hi]

def writeOne (i : Usize) (x : RE) (r : Enum (Iter K)) (s : Slice U8) :
    Result (EnumFlow (Iter K) (Slice U8)) := do
  let size ← sizes.c1 / K
  let lo ← i * size
  let j ← i + 1#usize
  let stop ← j * size
  let (t,back) ← core.slice.index.Slice.index_mut
    (core.slice.index.SliceIndexRangeUsizeSlice U8) s { start := lo, «end» := stop }
  let a ← serialize.compress_then_serialize_ring_element_u sizes.u sizes.block ops x
  let src ← lift a.to_slice
  let y ← core.slice.Slice.copy_from_slice core.marker.CopyU8 t src
  .ok (.cont (r,back y))

def PrefixU (u : PolyVec) (n : Nat) (s : Slice U8) : Prop :=
  s.val.length = 32*du*kvec ∧ ∀ j < 32*du*n, s.val[j]! = vecByte u j

theorem advance (u : PolyVec) (i : Usize) (hi : i.val < kvec) (x : RE)
    (hx : Binomial.Centered 1664 u[i.val] x) (r : Enum (Iter K)) (s : Slice U8)
    (h : PrefixU u i.val s) :
    writeOne i x r s ⦃ z => ∃ t, z = .cont (r,t) ∧ PrefixU u (i.val+1) t ⦄ := by
  obtain ⟨len,prev⟩ := h
  have rankBound := rank
  have positive : 0 < K.val := by rw [rankEq]; omega
  have sizeEq : sizes.c1.val / K.val = 32*du := by rcases p with ⟨_ | _ | _⟩ <;> rfl
  have total : 32*du*kvec ≤ 1408 := by rcases p with ⟨_ | _ | _⟩ <;> decide +kernel
  have fits := Nat.mul_le_mul_left (32*du) hi
  rw [Nat.mul_succ] at fits
  unfold writeOne
  step as ⟨size,hs⟩
  rw [sizeEq] at hs
  have fits' : (i.val+1)*size.val ≤ s.val.length := by
    rw [hs,Nat.mul_comm,Nat.mul_succ,len]
    exact fits
  have lo' : i.val*size.val = 32*du*i.val := by rw [hs,Nat.mul_comm]
  step as ⟨lo,hlo⟩
  step as ⟨j,hj⟩
  step as ⟨stop,hstop⟩
  rw [lo'] at hlo
  rw [hj,hs,Nat.mul_comm,Nat.mul_succ] at hstop
  step as ⟨t,back,ht,ls,hback⟩
  step with emitU _ _ hx as ⟨a,ha⟩
  have block := blockSize
  step as ⟨src,hsrc⟩
  step as ⟨out,hout⟩
  · rw [ls,hstop,hlo,Nat.add_sub_cancel_left,hsrc, Slice.length, Array.val_to_slice]
    exact block.symm.trans a.property.symm
  refine ⟨_,rfl,?_,?_⟩
  · rw [hback, Slice.setSlice!_val, List.length_setSlice!,len]
  intro k hk
  rw [hback,hout,hsrc,hlo,Array.val_to_slice,Slice.setSlice!_val]
  have al : a.val.length = 32*du := a.property.trans block
  rw [Nat.mul_succ] at hk
  refine Message.extend (vecByte u) (32*du*i.val) s.val a.val (by omega) prev ?_ k (by omega)
  intro m hm
  rw [atU _ _ hi _ (by omega)]
  exact ha m (by omega)

theorem writeU (u : PolyVec) (x : Product.Vec) (s : Slice U8)
    (hx : Noise.VecRep (Binomial.Centered 1664) u x) (hs : s.val.length = 32*du*kvec) :
    ∃ t, ind_cpa.compress_then_serialize_u sizes.c1 sizes.u sizes.block ops x s = .ok t ∧
      t.val = (encodeU u).toList.map byte := by
  suffices ind_cpa.compress_then_serialize_u sizes.c1 sizes.u sizes.block ops x s
      ⦃ r => PrefixU u K.val r ⦄ by
    obtain ⟨t,eq,len,h⟩ := spec_imp_exists this
    refine ⟨t,eq,List.ext_getElem (by simp [len]) ?_⟩
    intro j hj _
    have lt : j < 32*du*kvec := by omega
    rw [rankEq] at h
    have e := h j lt
    rw [getElem!_pos t.val j hj] at e
    simp only [e,vecByte,List.getElem_map,Vector.getElem_toList,Packing.getD _ _ lt]
  have body : (fun (t,a) => ind_cpa.compress_then_serialize_u_loop.body
      sizes.c1 sizes.u sizes.block ops (K := K) t a) = each (arrayIt K) writeOne := by
    funext ⟨t,a⟩
    unfold ind_cpa.compress_then_serialize_u_loop.body each
    dsimp only
    congr 1
    funext ⟨o,r⟩
    rcases o with _ | ⟨j,y⟩ <;> rfl
  simp only [ind_cpa.compress_then_serialize_u,
    Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
    core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default,bind_ok,
    ind_cpa.compress_then_serialize_u_loop,body]
  apply enumerate (arrayIt K) K.val (by rw [rankEq]; exact rank.trans (by decide))
    (fun n w => w = x.val.drop n)
    (fun j y => ∃ h : j < K.val, y = atIdx x ⟨j,h⟩)
    _ _ x.val rfl (PrefixU u) s ⟨hs, by simp⟩ writeOne
  · rintro j y r a hj ⟨_,rfl⟩ h
    exact advance u j (by rw [← rankEq]; exact hj) _ (hx ⟨j.val,hj⟩) r a h
  · rintro n w hn rfl
    refine ⟨_, _, ?_, ⟨hn,rfl⟩, rfl⟩
    change Result.ok ((x.val.drop n).head?, (x.val.drop n).drop 1) = _
    simp [List.head?_drop, List.getElem?_eq_getElem (show n < x.val.length by simpa using hn),
      atIdx, List.drop_drop]
    rfl
  · rintro w rfl
    refine ⟨(x.val.drop K.val).drop 1, ?_⟩
    change Result.ok ((x.val.drop K.val).head?, (x.val.drop K.val).drop 1) = _
    simp
    rfl

theorem writers : Cipher.Writers := ⟨writeU,writeV⟩

end MLKEM.Equivalence.Libcrux.Layout
