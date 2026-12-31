import MLKEM.Equivalence.Libcrux.Codecs.Message.MessageQuantize
import MLKEM.Equivalence.Libcrux.NTT.Forward.FirstLayer

/-! Unpack two bytes at a time and decompress each bit to 0 or 1665. -/

namespace MLKEM.Equivalence.Libcrux.Message
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Quantize

def bit (s : Slice U8) (j : Nat) := (s.val[j/8]!.val / 2^(j%8)) % 2

theorem single (x : U8) (s : Slice U8) (j : Nat)
    (hx : x.val = s.val[j/8]!.val >>> (j%8)) :
    Models.Libcrux.U8.Insts.Libcrux_secretsIntCastOps.as_i16 (x &&& 1#u8)
      ⦃ r => r.val = (bit s j : Int) ⦄ := by
  apply spec_mono (fromByte _)
  intro r hr
  have eq : (x &&& 1#u8).val = x.val % 2 := by
    change (x.bv &&& 1#8).toNat = _
    rw [BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 1
  rw [hr,eq,hx,Nat.shiftRight_eq_div_pow,bit]

theorem unpack (s : Slice U8) (hs : s.val.length = 2) :
    ops.deserialize_1 s ⦃ r => Digits (bit s) r ⦄ := by
  change vector.portable.deserialize_1 s ⦃ _ ⦄
  simp only [vector.portable.deserialize_1,
    SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
  simp only [vector.portable.serialize.deserialize_1, lift, bind_ok]
  step as ⟨b0, h0⟩
  have read0 : b0 = s.val[0]! := by rw [h0,getElem!_pos _ _ (by omega)]
  step with single b0 s 0 (by rw [read0]; rfl) as ⟨v0, hv0⟩
  step as ⟨a1, ha1, _⟩
  step with single a1 s 1 (by rw [ha1, read0]) as ⟨v1, hv1⟩
  step as ⟨a2, ha2, _⟩
  step with single a2 s 2 (by rw [ha2, read0]) as ⟨v2, hv2⟩
  step as ⟨a3, ha3, _⟩
  step with single a3 s 3 (by rw [ha3, read0]) as ⟨v3, hv3⟩
  step as ⟨a4, ha4, _⟩
  step with single a4 s 4 (by rw [ha4, read0]) as ⟨v4, hv4⟩
  step as ⟨a5, ha5, _⟩
  step with single a5 s 5 (by rw [ha5, read0]) as ⟨v5, hv5⟩
  step as ⟨a6, ha6, _⟩
  step with single a6 s 6 (by rw [ha6, read0]) as ⟨v6, hv6⟩
  step as ⟨a7, ha7, _⟩
  step with single a7 s 7 (by rw [ha7, read0]) as ⟨v7, hv7⟩
  step as ⟨b1, h1⟩
  have read1 : b1 = s.val[1]! := by rw [h1,getElem!_pos _ _ (by omega)]
  step with single b1 s 8 (by rw [read1]; rfl) as ⟨v8, hv8⟩
  step as ⟨a9, ha9, _⟩
  step with single a9 s 9 (by rw [ha9, read1]) as ⟨v9, hv9⟩
  step as ⟨a10, ha10, _⟩
  step with single a10 s 10 (by rw [ha10, read1]) as ⟨v10, hv10⟩
  step as ⟨a11, ha11, _⟩
  step with single a11 s 11 (by rw [ha11, read1]) as ⟨v11, hv11⟩
  step as ⟨a12, ha12, _⟩
  step with single a12 s 12 (by rw [ha12, read1]) as ⟨v12, hv12⟩
  step as ⟨a13, ha13, _⟩
  step with single a13 s 13 (by rw [ha13, read1]) as ⟨v13, hv13⟩
  step as ⟨a14, ha14, _⟩
  step with single a14 s 14 (by rw [ha14, read1]) as ⟨v14, hv14⟩
  step as ⟨a15, ha15, _⟩
  step with single a15 s 15 (by rw [ha15, read1]) as ⟨v15, hv15⟩
  simp only [Digits, Lanes, Array.make_val]
  intro j hj
  interval_cases j <;> assumption

theorem decodeBlock (m : Seed) (i : Nat) (hi : i < 16) (s : Slice U8)
    (hs : s.val = (packSeed m).val.slice (2*i) (2*i+2)) :
    (Aeneas.Std.bind (ops.deserialize_1 s) ops.decompress_1)
      ⦃ r => Transform.Block 3328 (Transform.values (decode1 m) i) r ⦄ := by
  have len : (packSeed m).val.length = 32 := (packSeed m).property
  have use (j : Nat) (hj : j < 16) :
      bit s j = (byteDecode 1 m 256).getD (i*16+j) 0 := by
    rw [bit, sliceGet hs (by omega) _ (by omega)]
    have hk : 2*i+j/8 < 32 := by omega
    rw [packSeed, pack, Array.from_val]
    change ((m.toList.map byte)[2*i+j/8]!.val / 2^(j%8)) % 2 = _
    rw [getElem!_pos _ _ (by simpa using hk), List.getElem_map, Vector.getElem_toList,
      Packing.getD _ _ (by omega), byteDecode, Vector.getElem_ofFn]
    simp only [List.range_one,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      one_mul, Nat.add_zero, pow_zero,mul_one, show (i*16+j)/8 = 2*i+j/8 by omega,
      show (i*16+j)%8 = j%8 by omega, Packing.getD _ _ hk]
    rfl
  step with unpack s (by rw [hs]; simp [List.slice,len]; omega) as ⟨x,hx⟩
  step with restore (f := bit s) (by intro j hj; exact Nat.mod_lt _ (by decide)) hx as ⟨y,hy⟩
  intro j hj
  have e := hy j hj
  dsimp only at e
  rw [use j hj, Packing.getD _ _ (by omega)] at e
  dsimp only [Transform.values,decode1]
  rw [Packing.getD _ _ (by omega), Vector.getElem_map]
  exact e

theorem read (m : Seed) : ∃ y,
    serialize.deserialize_then_decompress_message ops (packSeed m) = .ok y ∧
    Binomial.Centered 3328 (decode1 m) y := by
  apply spec_imp_exists
  unfold serialize.deserialize_then_decompress_message serialize.deserialize_then_decompress_message_loop
  rw [Portable.zero, bind_ok]
  let inv := fun k (x : RE) => ∀ j (hj : j < 16), j < k →
    Transform.Block 3328 (Transform.values (decode1 m) j) (Transform.row x j hj)
  refine Matrix.forRange 16#usize _ inv _ _ (by intro j hj h; omega) ?_ ?_
  · intro r y _ _ hn h
    simp only [serialize.deserialize_then_decompress_message_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_,rfl,fun j hj _ => h j hj hj⟩
  · intro r r' y lt _ hn h
    change r.start.val < 16 at lt
    simp only [serialize.deserialize_then_decompress_message_loop.body, hn, bind_ok]
    step as ⟨i,hi⟩
    step as ⟨j,hj⟩
    step as ⟨s,hs,_⟩
    rw [hj,hi, Array.val_to_slice] at hs
    obtain ⟨w,ew,hw⟩ := spec_imp_exists (Message.decodeBlock m r.start.val lt s hs)
    rw [← Aeneas.Std.bind_assoc,ew,bind_ok]
    step as ⟨v,hv⟩
    subst v
    refine ⟨_,rfl,?_⟩
    intro k hk hk'
    simp only [Transform.row,Matrix.atSet]
    by_cases e : k = r.start.val
    · subst k
      rw [if_pos rfl]
      exact hw
    · rw [if_neg e]
      exact h k hk (by omega)

end MLKEM.Equivalence.Libcrux.Message
