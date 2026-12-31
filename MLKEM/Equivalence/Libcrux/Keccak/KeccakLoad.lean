import MLKEM.Equivalence.Libcrux.Keccak.KeccakStore

/-! Decode each eight-byte chunk as a little-endian lane, then XOR the
loaded lanes into the Keccak state. The remaining lanes stay unchanged. -/

namespace MLKEM.Equivalence.Libcrux.SHA3
open Aeneas Aeneas.Std Result MLKEM.Models.Libcrux.SHA3 generic_keccak Models.Gaudi Models.Gaudi.FIPS202
open Equivalence.Statements (byte readBytes)

set_option maxRecDepth 8192

private theorem unpack_cons (b : BitVec 8) (l : List (BitVec 8)) :
    (BitVec.fromLEBytes (b::l)).toNat = b.toNat + 256*(BitVec.fromLEBytes l).toNat := by
  let a := BitVec.fromLEBytes l
  have ha : a.toNat <<< 8 < 2 ^ (8 * (b::l).length) := by
    rw [Nat.shiftLeft_eq, List.length_cons, Nat.mul_succ 8 l.length, pow_add]
    exact Nat.mul_lt_mul_of_pos_right a.isLt (by decide)
  have he : a.toNat < 2 ^ (8 * (b::l).length) := by rw [Nat.shiftLeft_eq] at ha; omega
  have hb : b.toNat < 2 ^ (8 * (b::l).length) := by
    have := b.isLt
    rw [List.length_cons, Nat.mul_succ 8 l.length, pow_add]
    have := Nat.two_pow_pos (8*l.length)
    omega
  rw [BitVec.fromLEBytes, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt ha,
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]
  rw [Nat.add_comm, Nat.mul_comm]

private theorem fromWord (a : Aeneas.Std.Array U8 8#usize) (b : Nat → UInt8) (p : Nat)
    (h : ∀ i : Fin 8, Matrix.atIdx a i = byte (b (p+i.val))) :
    core.num.U64.from_le_bytes a = word (pack b p).toBitVec := by
  have e : a.val = List.ofFn (fun i : Fin 8 => byte (b (p+i.val))) := by
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [List.getElem_ofFn]
    exact h ⟨i, by simpa using hi⟩
  apply UScalar.eq_of_val_eq
  simp only [UScalar.val, core.num.U64.from_le_bytes, BitVec.toNat_cast, UInt64.toNat_toBitVec]
  have le : (BitVec.fromLEBytes (a.val.map U8.bv)).toNat < 2^64 := by
    have := (BitVec.fromLEBytes (a.val.map U8.bv)).isLt
    simpa using this
  have el : a.val.map U8.bv = [(b (p+0)).toBitVec, (b (p+1)).toBitVec, (b (p+2)).toBitVec, (b (p+3)).toBitVec, (b (p+4)).toBitVec, (b (p+5)).toBitVec, (b (p+6)).toBitVec, (b (p+7)).toBitVec] := by
    rw [e]
    rfl
  have empty : (BitVec.fromLEBytes []).toNat = 0 := by rw [BitVec.fromLEBytes]; rfl
  rw [el] at le ⊢
  simp only [unpack_cons, empty, UInt8.toNat_toBitVec, Nat.mul_zero, Nat.add_zero,
    pack, UInt64.toNat_ofNat'] at le ⊢
  exact (Nat.mod_eq_of_lt le).symm

private theorem pack_zero (b : Nat → UInt8) (p : Nat) (h : ∀ i, p ≤ i → b i = 0) :
    pack b p = 0 := by
  simp (disch := omega) [pack,h]

private abbrev Flat := Aeneas.Std.Array U64 25#usize

private def Loaded (b : Nat → UInt8) (n : Nat) (a : Flat) : Prop :=
  ∀ k : Fin 25, k.val < n → Matrix.atIdx a k = word (pack b (8*k.val)).toBitVec

private def Xored (s : Models.Gaudi.State) (b : Nat → UInt8) (n : Nat) (a : Flat) : Prop :=
  ∀ k : Fin 25, Matrix.atIdx a k =
    if k.val < n then word (s[k.val] ^^^ pack b (8*k.val)).toBitVec else word s[k.val].toBitVec

private theorem mix (s : Models.Gaudi.State) (b : Nat → UInt8) (n : Usize) (a : Flat)
    (le : n.val ≤ 25) (ha : Loaded b n.val a) (pad : ∀ i, 8*n.val ≤ i → b i = 0) :
    simd.portable.load_block_loop1 ⟨0#usize,n⟩ (encode s).st a =
      ok (encode (injectBlock s b)).st := by
  suffices hh : simd.portable.load_block_loop1 ⟨0#usize,n⟩ (encode s).st a
      ⦃ r => r = (encode (injectBlock s b)).st ⦄ by
    obtain ⟨_,h,rfl⟩ := spec_imp_exists hh
    exact h
  unfold simd.portable.load_block_loop1
  apply Matrix.forRange n _ (Xored s b) _ _ ?_
  · intro r d _ _ hn hd
    unfold Matrix.Next at hn
    have e : d = (encode (injectBlock s b)).st := by
      have hh : (⟨d⟩ : State64) = encode (injectBlock s b) := by
        apply state_ext
        intro k
        change Matrix.atIdx d k = _
        rw [hd]
        simp only [Matrix.atIdx, encode, Array.from_val, List.getElem_ofFn, injectBlock, Vector.getElem_ofFn]
        split
        · rfl
        · rw [pack_zero b (8*k.val) (by intro i hi; exact pad i (by omega))]
          simp
      exact congrArg KeccakState.st hh
    simp [simd.portable.load_block_loop1.body, hn, e]
  · intro r r' d hi _ hn hd
    unfold Matrix.Next at hn
    have lt : r.start.val < 25 := by omega
    obtain ⟨j, hj, ej⟩ := UScalar.div_spec r.start (y := 5#usize) (by decide)
    obtain ⟨k, hk, ek⟩ := spec_imp_exists (UScalar.rem_spec r.start (y := 5#usize) (by decide))
    change j.val = r.start.val / 5 at ej
    change k.val = r.start.val % 5 at ek
    have hh : 25 < 2 ^ UScalarTy.Usize.numBits := (25#usize).hmax
    have h1 := wrapMul 5#usize j (by change 5 * j.val < _; omega)
    change _ = 5 * j.val at h1
    have h2 := wrapAdd (Usize.wrapping_mul 5#usize j) k (by omega)
    have he : Usize.wrapping_add (Usize.wrapping_mul 5#usize j) k = r.start :=
      UScalar.eq_of_val_eq (by omega)
    have cur := hd ⟨r.start.val, lt⟩
    rw [if_neg (by simp)] at cur
    have av := ha ⟨r.start.val, lt⟩ hi
    let x := word (s[r.start.val] ^^^ pack b (8*r.start.val)).toBitVec
    have hx : Xored s b (r.start.val+1) (d.set r.start x) := by
      intro p
      rw [Matrix.atSet,hd]
      split
      · rename_i h
        have eq : p = ⟨r.start.val,lt⟩ := Fin.ext h
        subst p
        rw [if_pos (by simp)]
      · simp only [show (p.val < r.start.val+1) = (p.val < r.start.val) from propext (by omega)]
    simp [simd.portable.load_block_loop1.body, hn, hj, hk, traits.get_ij, traits.set_ij,
      lift, he, Matrix.readAt d r.start lt, Matrix.readAt a r.start lt,
      Matrix.updateAt d r.start lt]
    have eg : Matrix.atIdx d ⟨r.start.val, lt⟩ ^^^ Matrix.atIdx a ⟨r.start.val, lt⟩ = x := by
      change Matrix.atIdx d (⟨r.start.val, lt⟩ : Fin 25) ^^^ Matrix.atIdx a (⟨r.start.val, lt⟩ : Fin 25) = _
      rw [cur, av]
      rfl
    rw [eg]
    exact hx
  · intro k
    simp only [Matrix.atIdx, encode, Array.from_val, List.getElem_ofFn, Nat.not_lt_zero, if_false]

private theorem readEight (src : Equivalence.Statements.ByteSlice) (lo stop : Usize)
    (he : stop.val = lo.val + 8) (hf : stop.val ≤ src.val.length) :
    ∃ t, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      src ⟨lo,stop⟩ = ok t ∧ t.val = src.val.slice lo.val stop.val ∧ t.length = 8 := by
  apply spec_imp_exists
  step as ⟨t,ht,hl⟩
  exact ⟨ht,by omega⟩

theorem loadBlock (s : Models.Gaudi.State) (b : Nat → UInt8) (rate : Usize)
    (src : Equivalence.Statements.ByteSlice) (off : Usize) (le : rate.val ≤ 200) (al : rate.val % 8 = 0)
    (fits : off.val + rate.val ≤ src.val.length)
    (bytes : ∀ i, i < rate.val → src.val[off.val + i]! = byte (b i))
    (pad : ∀ i, rate.val ≤ i → b i = 0) :
    simd.portable.load_block rate (encode s).st src off = ok (encode (injectBlock s b)).st := by
  obtain ⟨n,hn,en⟩ := UScalar.div_spec rate (y := 8#usize) (by decide)
  change n.val = rate.val / 8 at en
  have eq : 8*n.val = rate.val := by omega
  suffices hh : simd.portable.load_block rate (encode s).st src off
      ⦃ r => r = (encode (injectBlock s b)).st ⦄ by
    obtain ⟨_,h,rfl⟩ := spec_imp_exists hh
    exact h
  simp only [simd.portable.load_block, hn, bind_ok, simd.portable.load_block_loop0]
  apply WP.spec_bind (Pₘ := Loaded b n.val)
  swap
  · intro d hd
    rw [mix s b n d (by omega) hd (by rw [eq]; exact pad), WP.spec_ok]
  apply Matrix.forRange n _ (Loaded b) _ _ (by intro k hk; omega)
  · intro r d _ _ h hd
    unfold Matrix.Next at h
    simp [simd.portable.load_block_loop0.body, h, hd]
  · intro r r' d hi _ h hd
    unfold Matrix.Next at h
    let lo := Usize.wrapping_add off (Usize.wrapping_mul 8#usize r.start)
    let stop := Usize.wrapping_add lo 8#usize
    have lt : r.start.val < 25 := by omega
    have mx := sliceBound src
    have m := wrapMul 8#usize r.start (by change 8 * r.start.val < _; omega)
    change _ = 8 * r.start.val at m
    have pos : lo.val = off.val + 8*r.start.val := by unfold lo; rw [wrapAdd _ _ (by omega), m]
    have endp : stop.val = lo.val + 8 := wrapAdd lo 8#usize (by change lo.val + 8 < _; omega)
    obtain ⟨t, ht, et, tl⟩ := readEight src lo stop endp (by omega)
    let buf : Aeneas.Std.Array U8 8#usize := .from t.val tl
    have bw : core.num.U64.from_le_bytes buf = word (pack b (8*r.start.val)).toBitVec := by
      apply fromWord
      intro i
      simp only [Matrix.atIdx, buf, Array.from_val]
      change t.val[i.val]'(by change t.val.length = 8 at tl; omega) = _
      rw [← getElem!_pos, et, List.getElem!_slice _ _ _ _ (by omega), pos, Nat.add_assoc]
      exact bytes _ (by omega)
    have tr : core.array.TryFromArrayCopySlice.try_from 8#usize core.marker.CopyU8 t =
        ok (.Ok buf) := by
      unfold core.array.TryFromArrayCopySlice.try_from
      rw [dif_pos (show t.length = (8#usize).val from tl)]
    have hw : Loaded b (r.start.val+1) (d.set r.start (word (pack b (8*r.start.val)).toBitVec)) := by
      intro i hil
      rw [Matrix.atSet]
      split
      · rename_i e; rw [e]
      · exact hd i (by omega)
    simp [stop, lo] at ht
    simp [simd.portable.load_block_loop0.body, h, lift, ht, tr, core.result.Result.unwrap,
      bw, Matrix.updateAt d r.start lt, hw]

end MLKEM.Equivalence.Libcrux.SHA3
