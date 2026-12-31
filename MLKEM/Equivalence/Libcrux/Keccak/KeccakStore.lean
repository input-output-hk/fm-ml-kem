import MLKEM.Equivalence.Libcrux.Keccak.Keccak
import MLKEM.Equivalence.Statements.Hashes

/-! Full and partial lane writes by the portable sponge. The proof tracks the prefix
already written and identifies each little-endian byte with FIPS 202 output. -/

namespace MLKEM.Equivalence.Libcrux.SHA3
open Aeneas Aeneas.Std Result MLKEM.Models.Libcrux.SHA3 generic_keccak Models.Gaudi Models.Gaudi.FIPS202 Equivalence.Statements

set_option maxRecDepth 8192

theorem wrapMul (a b : Usize) (h : a.val * b.val < 2 ^ UScalarTy.Usize.numBits) :
    (Usize.wrapping_mul a b).val = a.val * b.val := by
  change (a.bv * b.bv).toNat = _
  rw [BitVec.toNat_mul]
  exact Nat.mod_eq_of_lt h

theorem wrapAdd (a b : Usize) (h : a.val + b.val < 2 ^ UScalarTy.Usize.numBits) :
    (Usize.wrapping_add a b).val = a.val + b.val := by
  change (a.bv + b.bv).toNat = _
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem sliceBound (s : Equivalence.Statements.ByteSlice) : s.val.length < 2 ^ UScalarTy.Usize.numBits := by
  simpa using s.len.hmax

private theorem getWord (s : Models.Gaudi.State) (i j k : Usize)
    (hi : i.val < 25) (hj : j.val = i.val / 5) (hk : k.val = i.val % 5) :
    traits.get_ij item (encode s).st j k = ok (word s[i.val].toBitVec) := by
  have hh : 25 < 2 ^ UScalarTy.Usize.numBits := (25#usize).hmax
  have h1 := wrapMul 5#usize j (by change 5 * j.val < _; omega)
  change _ = 5 * j.val at h1
  have h2 := wrapAdd (Usize.wrapping_mul 5#usize j) k (by omega)
  have he : (Usize.wrapping_add (Usize.wrapping_mul 5#usize j) k).val = i.val := by omega
  simp only [traits.get_ij, lift, bind_ok]
  rw [Matrix.readAt _ _ (by rw [he]; exact hi)]
  simp only [Matrix.atIdx, encode, Array.from_val, List.getElem_ofFn, he]

private theorem prefix_set (xs ys : List U8) (i : Nat) (h : i+ys.length ≤ xs.length) :
    (xs.setSlice! i ys).take (i+ys.length) = xs.take i ++ ys := by
  simp only [List.setSlice!, Nat.min_eq_left (show ys.length ≤ xs.length-i by omega), List.take_length]
  exact List.take_left' (by simp; omega)

private theorem bytes_word (s : Models.Gaudi.State) (i n : Nat) (hi : i < 25) (hn : 8*i+8 ≤ n) :
    (core.num.U64.to_le_bytes (word s[i].toBitVec)).val =
      (((output n s).toList.map byte).drop (8*i)).take 8 := by
  apply List.ext_getElem
  · simp; omega
  intro j hj _
  have lt : j < 8 := by simpa using hj
  rw [List.getElem_take, List.getElem_drop, List.getElem_map, Vector.getElem_toList]
  simp only [output, Vector.getElem_ofFn]
  simp only [Nat.mul_add_div (by decide : 8 > 0), Nat.div_eq_of_lt lt, Nat.add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt lt, Packing.getD s 0 hi, byte, core.num.U64.to_le_bytes,
    Array.from_val, List.getElem_map, word]
  congr 1
  apply BitVec.eq_of_getElem_eq
  intro k hk
  change k < 8 at hk
  rw [BitVec.getElem_toLEBytes_eq_getElem _ _ _ _ hk (by omega),
    BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat, UInt64.toNat_toBitVec,
    UInt8.toNat_toBitVec, UInt8.toNat_ofNat', Nat.testBit_mod_two_pow]
  rw [show 256^j = 2^(8*j) by rw [pow_mul]; rfl, Nat.testBit_div_two_pow]
  simp [hk, Nat.add_comm]

private def Written (s : Models.Gaudi.State) (dst : Equivalence.Statements.ByteSlice) (off n i : Nat)
    (out : Equivalence.Statements.ByteSlice) : Prop :=
  out.val.length = dst.val.length ∧
  out.val.take (off + 8*i) = dst.val.take off ++ ((output n s).toList.map byte).take (8*i)

private theorem storeLoop (s : Models.Gaudi.State) (dst : Equivalence.Statements.ByteSlice) (off octets : Usize)
    (n : Nat) (hn : 8*octets.val ≤ n) (le : n ≤ 200) (hf : off.val+n ≤ dst.val.length) :
    simd.portable.store_block_loop ⟨0#usize,octets⟩ (encode s).st dst off
      ⦃ r => Written s dst off.val n octets.val r ⦄ := by
  unfold simd.portable.store_block_loop
  apply Matrix.forRange octets _ (Written s dst off.val n) _ _ (by simp [Written])
  · intro r b _ _ h hb
    unfold Matrix.Next at h
    simp [simd.portable.store_block_loop.body, h, hb]
  · intro r r' b hi _ h hb
    unfold Matrix.Next at h
    have lt : r.start.val < 25 := by omega
    obtain ⟨j, hj, ej⟩ := UScalar.div_spec r.start (y := 5#usize) (by decide)
    obtain ⟨k, hk, ek⟩ := spec_imp_exists (UScalar.rem_spec r.start (y := 5#usize) (by decide))
    have get := getWord s r.start j k lt ej ek
    let lo := Usize.wrapping_add off (Usize.wrapping_mul 8#usize r.start)
    let stop := Usize.wrapping_add lo 8#usize
    have mx := sliceBound dst
    have m := wrapMul 8#usize r.start (by change 8 * r.start.val < _; omega)
    change _ = 8 * r.start.val at m
    have pos : lo.val = off.val + 8*r.start.val := by unfold lo; rw [ wrapAdd _ _ (by omega), m]
    have endp : stop.val = lo.val + 8 := wrapAdd lo 8#usize (by change lo.val + 8 < _; omega)
    obtain ⟨bl, bp⟩ := hb
    simp [simd.portable.store_block_loop.body, h, hj, hk, get, lift]
    step as ⟨t,back,ht,ls,hback⟩
    step as ⟨u,hu⟩
    refine ⟨_,rfl,?_,?_⟩
    · rw [hback, Slice.setSlice!_val]
      exact (List.length_setSlice! _ _ _).trans bl
    rw [hback, hu, Slice.setSlice!_val, Array.val_to_slice]
    let a := core.num.U64.to_le_bytes (word s[r.start.val].toBitVec)
    have al : a.val.length = 8 := a.property
    change (b.val.setSlice! lo.val a.val).take _ = _
    rw [show off.val+8*(r.start.val+1) = lo.val + a.val.length by omega,
      prefix_set _ _ _ (by omega), pos, bp]
    unfold a
    rw [bytes_word s _ n lt (by omega), Nat.mul_succ, List.take_add (i := 8*r.start.val), List.append_assoc]

theorem storeAligned (s : Models.Gaudi.State) (dst : Equivalence.Statements.ByteSlice) (off rate len : Usize)
    (hal : len.val % 8 = 0) (le : len.val ≤ 200) (hf : off.val+len.val ≤ dst.val.length) :
    ∃ out, simd.portable.store_block rate (encode s).st dst off len = ok out ∧
      out.val.length = dst.val.length ∧
      out.val.take (off.val + len.val) = dst.val.take off.val ++ (output len.val s).toList.map byte := by
  obtain ⟨j, hj, ej⟩ := UScalar.div_spec len (y := 8#usize) (by decide)
  obtain ⟨k, hk, ek⟩ := spec_imp_exists (UScalar.rem_spec len (y := 8#usize) (by decide))
  change j.val = len.val / 8 at ej
  change k.val = len.val % 8 at ek
  have eq : 8*j.val = len.val := by omega
  have hz : k = 0#usize := UScalar.eq_of_val_eq (ek.trans hal)
  obtain ⟨out, ho, hl, hv⟩ := spec_imp_exists (storeLoop s dst off j len.val eq.le le hf)
  refine ⟨out, ?_, hl, ?_⟩
  · simp [simd.portable.store_block, hj, ho, hk, hz]
  · rw [eq, List.take_of_length_le (show ((output len.val s).toList.map byte).length ≤ len.val by simp)] at hv
    exact hv

theorem output_prefix (s : Models.Gaudi.State) (m n : Nat) (h : m ≤ n) :
    ((output n s).toList.map byte).take m = (output m s).toList.map byte := by
  apply List.ext_getElem (by simp [h])
  intro i hi _
  rw [List.getElem_take, List.getElem_map, List.getElem_map, Vector.getElem_toList, Vector.getElem_toList]
  simp only [output, Vector.getElem_ofFn]

private theorem endWord (s : Models.Gaudi.State) (i n : Nat) (hi : i < 25)
    (lo : 8*i ≤ n) (hn : n < 8*i+8) :
    (core.num.U64.to_le_bytes (word s[i].toBitVec)).val.take (n-8*i) =
      ((output n s).toList.map byte).drop (8*i) := by
  rw [bytes_word s _ 200 hi (by omega), ← output_prefix s n 200 (by omega),
    List.take_take, Nat.min_eq_left (by omega), List.drop_take]

theorem storeBlock (s : Models.Gaudi.State) (dst : Equivalence.Statements.ByteSlice) (off rate len : Usize)
    (le : len.val ≤ 200) (hf : off.val+len.val ≤ dst.val.length) :
    ∃ out, simd.portable.store_block rate (encode s).st dst off len = ok out ∧
      out.val.length = dst.val.length ∧
      out.val.take (off.val + len.val) = dst.val.take off.val ++ (output len.val s).toList.map byte := by
  by_cases al : len.val % 8 = 0
  · exact storeAligned s dst off rate len al le hf
  obtain ⟨j, hj, ej⟩ := UScalar.div_spec len (y := 8#usize) (by decide)
  obtain ⟨k, hk, ek⟩ := spec_imp_exists (UScalar.rem_spec len (y := 8#usize) (by decide))
  change j.val = len.val / 8 at ej
  change k.val = len.val % 8 at ek
  have lt : j.val < 25 := by omega
  have gt : k > 0#usize := by scalar_tac
  obtain ⟨d,hd,ld,vd⟩ := spec_imp_exists (storeLoop s dst off j len.val (by omega) le hf)
  apply spec_imp_exists
  simp only [simd.portable.store_block, hj, hd, hk, bind_ok, if_pos gt]
  obtain ⟨r, hr, er⟩ := UScalar.div_spec j (y := 5#usize) (by decide)
  obtain ⟨c, hc, ec⟩ := spec_imp_exists (UScalar.rem_spec j (y := 5#usize) (by decide))
  simp only [hr, hc, getWord s j r c lt er ec, bind_ok, lift]
  let lo := Usize.wrapping_sub (Usize.wrapping_add off len) k
  let stop := Usize.wrapping_add lo k
  have mx := sliceBound dst
  have endp := wrapAdd off len (by omega)
  have hlo : lo.val = off.val + 8*j.val := by
    unfold lo
    unfold Usize.wrapping_sub UScalar.wrapping_sub
    change (BitVec.sub (Usize.wrapping_add off len).bv k.bv).toNat = _
    erw [BitVec.toNat_sub_of_le (by exact (show k.val ≤ (Usize.wrapping_add off len).val by omega))]
    change (Usize.wrapping_add off len).val - k.val = _
    omega
  have hstop : stop.val = off.val + len.val := by unfold stop; rw [wrapAdd _ _ (by omega)]; omega
  step as ⟨t,back,ht,ls,hback⟩
  step as ⟨u,hu,lu⟩
  step as ⟨v,hv⟩
  · change t.length = stop.val - lo.val at ls
    omega
  rw [hback, hv, Slice.setSlice!_val]
  change (d.val.setSlice! lo.val u.val).length = _ ∧ (d.val.setSlice! lo.val u.val).take _ = _
  change u.val.length = k.val at lu
  have he : u.val = ((output len.val s).toList.map byte).drop (8*j.val) := by
    rw [hu, Array.val_to_slice, List.slice, List.drop_zero, Nat.sub_zero]
    rw [show k.val = len.val - 8*j.val by omega]
    exact endWord s j.val len.val lt (by omega) (by omega)
  rw [List.length_setSlice!, show off.val+len.val = lo.val+u.val.length by omega,
    prefix_set _ _ _ (by omega), hlo, vd, he, List.append_assoc, List.take_append_drop]
  exact ⟨ld,rfl⟩

end MLKEM.Equivalence.Libcrux.SHA3
