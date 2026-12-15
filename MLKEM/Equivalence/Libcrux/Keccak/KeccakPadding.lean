import MLKEM.Equivalence.Libcrux.Keccak.KeccakLoad

/-! The final input block copies the suffix, inserts the domain byte and sets
the high bit. If the two indices coincide, OR agrees with XOR because
the two supported domain bytes have a clear high bit. -/

namespace MLKEM.Equivalence.Libcrux.SHA3
open Aeneas Aeneas.Std Result MLKEM.Models.Libcrux.SHA3 generic_keccak Models.Gaudi Models.Gaudi.FIPS202
open Equivalence.Statements (byte readBytes)

set_option maxRecDepth 8192

theorem wrapSub (a b : Usize) (h : b.val ≤ a.val) :
    (Usize.wrapping_sub a b).val = a.val - b.val := by
  change (a.bv - b.bv).toNat = _
  exact BitVec.toNat_sub_of_le (by exact h)

private def filled (rate : Usize) (src : Equivalence.Statements.ByteSlice) (off len : Usize) :
    Result (Aeneas.Std.Array U8 rate) := do
  let buffer := Aeneas.Std.Array.repeat rate 0#u8
  let (s, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
    (core.slice.index.SliceIndexRangeUsizeSlice U8)) buffer ⟨0#usize,len⟩
  let i ← lift (Usize.wrapping_add off len)
  let t ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) src ⟨off,i⟩
  let u ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s t
  ok (back u)

private theorem fill_eq (rate : Usize) (src : Equivalence.Statements.ByteSlice) (off len : Usize)
    (lt : len.val < rate.val) (eq : off.val+len.val = src.val.length) :
    ∃ a, filled rate src off len = ok a ∧
      a.val = (List.replicate rate.val 0#u8).setSlice! 0 (src.val.drop off.val) := by
  have mx := sliceBound src
  have he := wrapAdd off len (by omega)
  apply WP.spec_imp_exists
  unfold filled
  step as ⟨s,back,hs,ls,hback⟩
  step as ⟨i,hi⟩
  step as ⟨t,ht,tl⟩
  step as ⟨u,hu⟩
  · rw [ls,tl,hi,he]; omega
  rw [hback,hu,ht,hi,List.slice,he,eq,List.take_of_length_le (by simp), Aeneas.Std.Array.repeat_val]

theorem clear_eq {α : Type} {n : Usize} (a : Aeneas.Std.Array α n) (z : α) :
    ∃ r, Models.Libcrux.Externals.clear (fun _ => ok z) a = ok r := by
  have hm : ∀ l : List α, l.mapM (fun _ => ok z) = ok (l.map (fun _ => z)) := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp [List.mapM_cons, ih]; rfl
  simp [Models.Libcrux.Externals.clear, hm, Models.Libcrux.Externals.intoArray]

private theorem prepad {rate len : Usize} (a : Aeneas.Std.Array U8 rate)
    (xs : List U8) (eq : xs.length = len.val) (domain : UInt8)
    (ha : a.val = (List.replicate rate.val 0#u8).setSlice! 0 xs)
    (i : Fin rate.val) :
    Matrix.atIdx (a.set len (byte domain)) i =
      byte (if i.val = len.val then domain else
        (xs.map (fun x => UInt8.ofBitVec x.bv))[i.val]?.getD 0) := by
  rw [Matrix.atSet]
  split
  · rfl
  · unfold Matrix.atIdx
    rw [← getElem!_pos, ha, List.getElem?_map]
    by_cases h : i.val < xs.length
    · rw [List.getElem!_setSlice!_middle _ _ _ _ (by simp [h]), Nat.sub_zero,
        List.getElem?_eq_getElem h, getElem!_pos xs _ h]
      rfl
    · rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), List.getElem?_eq_none (by omega),
        getElem!_pos _ _ (by simp), List.getElem_replicate]
      rfl

private theorem padded_eq {rate len : Usize} (a : Aeneas.Std.Array U8 rate)
    (xs : List U8) (eq : xs.length = len.val) (domain : UInt8)
    (dom : domain = 6 ∨ domain = 31)
    (ha : a.val = (List.replicate rate.val 0#u8).setSlice! 0 xs)
    (lt : len.val < rate.val) (last : Usize) (el : last.val + 1 = rate.val)
    (hl : last.val < rate.val) (i : Fin rate.val) :
    let a' := a.set len (byte domain)
    let top := Matrix.atIdx a' ⟨last.val,hl⟩ ||| 128#u8
    Matrix.atIdx (a'.set last top) i =
      byte (padded rate.val domain (xs.map fun x => UInt8.ofBitVec x.bv) i.val) := by
  dsimp only
  rw [Matrix.atSet, prepad a xs eq domain ha, prepad a xs eq domain ha, padded, List.length_map, eq]
  split
  · rename_i e
    rw [e, if_pos el]
    dsimp only
    split
    · rcases dom with rfl | rfl <;> rfl
    · rw [List.getElem?_eq_none (by rw [List.length_map]; omega)]
      rfl
  · rw [if_neg (show i.val + 1 ≠ rate.val by omega)]
    simp

private def final (rate : Usize) (delim : U8) (state : Matrix.Arr U64 25#usize)
    (len : Usize) (a : Matrix.Arr U8 rate) : Result (Matrix.Arr U64 25#usize) := do
  let a' ← a.update len delim
  let last ← lift (Usize.wrapping_sub rate 1#usize)
  let v ← a'.index_usize last
  let top ← lift (v ||| 128#u8)
  let buf ← a'.update last top
  let src ← lift buf.to_slice
  let st ← simd.portable.load_block rate state src 0#usize
  let _ ← MLKEM.Models.Libcrux.SHA3.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
    U8.Insts.Libcrux_secretsZeroizationZeroize buf
  ok st

private theorem load_last_eq (rate : Usize) (delim : U8) (state : Matrix.Arr U64 25#usize)
    (src : Equivalence.Statements.ByteSlice) (off len : Usize) :
    simd.portable.load_last rate delim state src off len =
      (filled rate src off len >>= final rate delim state len) := by
  simp [simd.portable.load_last, filled, final, bind_assoc]

theorem loadLast (s : Models.Gaudi.State) (domain : UInt8) (dom : domain = 6 ∨ domain = 31)
    (rate : Usize) (src : Equivalence.Statements.ByteSlice) (off len : Usize)
    (le : rate.val ≤ 200) (al : rate.val % 8 = 0)
    (lt : len.val < rate.val) (eq : off.val+len.val = src.val.length) :
    simd.portable.load_last rate (byte domain) (encode s).st src off len =
      ok (encode (injectBlock s (padded rate.val domain ((readBytes src).drop off.val)))).st := by
  obtain ⟨a,ha,ea⟩ := fill_eq rate src off len lt eq
  let last := Usize.wrapping_sub rate 1#usize
  have ee : last.val = rate.val - 1 := wrapSub _ _ (by change 1 ≤ rate.val; omega)
  have hl : last.val < rate.val := by omega
  let a' := a.set len (byte domain)
  let top := Matrix.atIdx a' ⟨last.val,hl⟩ ||| 128#u8
  let buf := a'.set last top
  let b := padded rate.val domain ((readBytes src).drop off.val)
  have size : (src.val.drop off.val).length = len.val := by rw [List.length_drop]; omega
  have block : simd.portable.load_block rate (encode s).st buf.to_slice 0#usize =
      ok (encode (injectBlock s b)).st := by
    apply loadBlock _ _ _ _ _ le al (by simp)
    · intro i hi
      change buf.val[0+i]! = _
      rw [Nat.zero_add, getElem!_pos _ _ (by rw [buf.property]; exact hi)]
      unfold b readBytes
      rw [← List.map_drop]
      exact padded_eq a _ size domain dom ea lt last (by omega) hl ⟨i,hi⟩
    · intro i hi
      have l : ((readBytes src).drop off.val).length = len.val := by simp [readBytes]; omega
      unfold b padded
      rw [if_neg (show i ≠ ((readBytes src).drop off.val).length by omega),
        if_neg (show i+1 ≠ rate.val by omega), List.getElem?_eq_none (show ((readBytes src).drop off.val).length ≤ i by omega)]
      rfl
  obtain ⟨z,hz⟩ := clear_eq buf 0#u8
  rw [load_last_eq,ha]
  simp only [bind_tc_ok, final, lift, Matrix.updateAt a len lt]
  rw [Matrix.readAt _ _ hl]
  simp only [bind_tc_ok]
  rw [Matrix.updateAt _ _ hl]
  simp only [bind_tc_ok]
  unfold buf top a' last at block hz
  rw [block]
  have clear : MLKEM.Models.Libcrux.SHA3.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
      U8.Insts.Libcrux_secretsZeroizationZeroize buf = ok z := hz
  unfold buf top a' last at clear
  simp only [bind_tc_ok]
  rw [clear]
  rfl

end MLKEM.Equivalence.Libcrux.SHA3
