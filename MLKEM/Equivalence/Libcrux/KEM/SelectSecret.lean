import MLKEM.Equivalence.Libcrux.PKE.EncryptionKey

/-! Functional correctness of the ciphertext comparison and masked
selection. Timing and other side channels are outside this model. -/

namespace MLKEM.Equivalence.Libcrux.Decapsulation
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable KeyGeneration
open Matrix (K rankEq)
open Models.Libcrux.constant_time_ops

private theorem barrierEq (x : U8) : barrier.ct_barrier_u8 x = .ok x := by
  simp only [barrier.ct_barrier_u8, core.hint.black_box, bind_ok,
    Models.Libcrux.U8.Insts.Libcrux_secretsZeroizationZeroize.zeroize]

theorem nonzero (x : U8) : is_non_zero x = .ok (if x = 0#u8 then 0#u8 else 1#u8) := by
  have sp : inz x ⦃ r => r = (if x = 0#u8 then 0#u8 else 1#u8) ⦄ := by
    unfold inz
    step*
    rw [result_post, UScalar.eq_equiv]
    change (i2.bv.setWidth 8 &&& 1#8).toNat = _
    rw [i1_post, i_post, value1_post] at i2_post1
    have e := congrArg (fun t : BitVec 16 => (t.setWidth 8 &&& 1#8).toNat) i2_post1
    refine e.trans ?_
    change (((((~~~(x.bv.setWidth 16)) + 1#16) >>> 8).setWidth 8) &&& 1#8).toNat = _
    rw [BitVec.toNat_and, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_setWidth, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.and_one_is_mod]
    have bound : x.bv.toNat < 256 := x.bv.isLt
    split
    · subst x; decide
    · rename_i h
      rw [UScalar.eq_equiv] at h
      change ¬x.bv.toNat = 0 at h
      change _ = 1
      omega
  obtain ⟨_, eq, rfl⟩ := spec_imp_exists sp
  unfold is_non_zero
  rw [eq, bind_ok]
  exact barrierEq _

theorem zeroTest (a x y : U8) : a ||| (x ^^^ y) = 0#u8 ↔ a = 0#u8 ∧ x = y := by
  have eq (b c : U8) : b = c ↔ b.bv = c.bv := by cases b; cases c; simp
  rw [eq, eq a, eq x]
  change a.bv ||| (x.bv ^^^ y.bv) = 0#8 ↔ a.bv = 0#8 ∧ x.bv = y.bv
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]

theorem compareBytes (lhs rhs : Slice U8) (hl : lhs.val.length = rhs.val.length) :
    compare_ciphertexts_in_constant_time lhs rhs =
      .ok (if lhs.val = rhs.val then 0#u8 else 1#u8) := by
  let inv := fun n (a : U8) => a = 0#u8 ↔ ∀ i : Nat, i < n → lhs.val[i]! = rhs.val[i]!
  have sp : compare_loop ⟨0#usize, lhs.len⟩ lhs rhs 0#u8 ⦃ r => inv lhs.len.val r ⦄ := by
    unfold compare_loop
    apply Matrix.forRange lhs.len _ inv _ _ (by simp [inv])
    · intro r a _ _ hn h
      simp only [compare_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, h⟩
    · intro r r' a lt _ hn h
      simp only [compare_loop.body, hn, bind_ok]
      step as ⟨x, hx⟩
      step as ⟨y, hy⟩
      simp only [lift, bind_ok, spec_ok]
      refine ⟨_, rfl, ?_⟩
      unfold inv at h ⊢
      rw [zeroTest, h]
      have cur : lhs.val[r.start.val]! = x ∧ rhs.val[r.start.val]! = y := by
        rw [getElem!_pos _ _ (by scalar_tac), getElem!_pos _ _ (by scalar_tac), hx, hy]
        simp
      constructor
      · rintro ⟨pre, eq⟩ i hi
        by_cases e : i = r.start.val
        · rw [e, cur.1, cur.2, eq]
        · exact pre i (by omega)
      · intro all
        exact ⟨fun i hi => all i (by omega), by rw [← cur.1, ← cur.2]; exact all _ (by omega)⟩
  obtain ⟨r, ret, hr⟩ := spec_imp_exists sp
  have iff : r = 0#u8 ↔ lhs.val = rhs.val := by
    unfold inv at hr
    rw [hr]
    constructor
    · intro all
      apply List.ext_getElem hl
      intro i hi hj
      simpa only [getElem!_pos lhs.val i hi, getElem!_pos rhs.val i hj] using all i hi
    · intro e i _
      rw [e]
  unfold compare_ciphertexts_in_constant_time constant_time_ops.compare
  simp only [ret, bind_ok, nonzero, iff]
  exact barrierEq _

def BitMask (same : Bool) : U8 :=
  core.num.U8.wrapping_sub (if same then 0#u8 else 1#u8) 1#u8

theorem selectByte (same : Bool) (x y : U8) :
    ((x &&& BitMask same) ||| (y &&& ~~~BitMask same)) = if same then x else y := by
  rw [UScalar.eq_equiv]
  cases same
  · change ((x.bv &&& 0#8) ||| (y.bv &&& ~~~(0#8))).toNat = y.bv.toNat
    simp
  · change ((x.bv &&& BitVec.allOnes 8) ||| (y.bv &&& ~~~BitVec.allOnes 8)).toNat = x.bv.toNat
    simp

theorem selectBytes (same : Bool) (x y : Seed) :
    select_ct_loop ⟨0#usize, constants.SHARED_SECRET_SIZE⟩ (packSeed x).to_slice
      (packSeed y).to_slice (BitMask same) (Array.repeat 32#usize 0#u8) =
      .ok (packSeed (if same then x else y)) := by
  let out := packSeed (if same then x else y)
  let inv := fun n (v : Equivalence.Statements.Buffer 32#usize) =>
    ∀ j : Fin (32#usize).val, j.val < n → Matrix.atIdx v j = Matrix.atIdx out j
  suffices select_ct_loop ⟨0#usize, 32#usize⟩ (packSeed x).to_slice (packSeed y).to_slice
      (BitMask same) (Array.repeat 32#usize 0#u8) ⦃ r => inv (32#usize).val r ⦄ by
    obtain ⟨v, eq, ok⟩ := spec_imp_exists this
    unfold constants.SHARED_SECRET_SIZE
    rw [eq]
    apply congrArg Result.ok
    apply Aeneas.Std.Array.ext
    apply List.ext_getElem (v.property.trans out.property.symm)
    intro i hi _
    rw [v.property] at hi
    exact ok ⟨i, hi⟩ hi
  unfold select_ct_loop
  apply Matrix.forRange 32#usize _ inv _ _ (by intro j hj; omega)
  · intro r a _ _ hn h
    simp only [select_ct_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
  · intro r r' a lt _ hn h
    simp only [select_ct_loop.body, hn, bind_ok]
    step as ⟨u, hu⟩
    simp only [lift, bind_ok]
    step as ⟨v, hv⟩
    step as ⟨t, ht⟩
    subst t
    refine ⟨_, rfl, ?_⟩
    intro j hj
    rw [Matrix.atSet]
    split
    · have e : j = ⟨r.start.val, lt⟩ := Fin.ext (by assumption)
      rw [selectByte, e]
      simp only [Array.val_to_slice] at hu hv
      cases same
      · exact hv
      · exact hu
    · exact h j (by omega)

variable [p : Params]

theorem packedEq (x y : Ciphertext) :
    ((portable p).packCt x).value.to_slice.val = ((portable p).packCt y).value.to_slice.val ↔
      x = y := by
  constructor
  · intro eq
    have mapped := congrArg (List.map fun b : U8 => UInt8.ofBitVec b.bv) eq
    simp only [Array.val_to_slice, Equivalence.Statements.Portable.packCt, pack, Array.from_val] at mapped
    change ((x.1 ++ x.2).toList.map byte).map _ = ((y.1 ++ y.2).toList.map byte).map _ at mapped
    rw [List.map_map, List.map_map, show (fun b : U8 => UInt8.ofBitVec b.bv) ∘ byte = id by rfl,
      List.map_id, List.map_id, Vector.toList_append, Vector.toList_append] at mapped
    have left := congrArg (List.take x.1.toList.length) mapped
    have right := congrArg (List.drop x.1.toList.length) mapped
    have len : x.1.toList.length = y.1.toList.length := by simp
    rw [List.take_left, len, List.take_left] at left
    rw [List.drop_left, len, List.drop_left] at right
    exact Prod.ext (Vector.toList_inj.mp left) (Vector.toList_inj.mp right)
  · rintro rfl; rfl

theorem chooseSecret (ct expected : Ciphertext) (key reject : Seed) :
    compare_ciphertexts_select_shared_secret_in_constant_time
      ((portable p).packCt ct).value.to_slice ((portable p).packCt expected).value.to_slice
      (packSeed key).to_slice (packSeed reject).to_slice =
      .ok (packSeed (if expected != ct then reject else key)) := by
  unfold compare_ciphertexts_select_shared_secret_in_constant_time
    select_shared_secret_in_constant_time select_ct
  rw [compareBytes _ _ (by scalar_tac), bind_ok, nonzero, bind_ok]
  simp only [packedEq, lift, bind_ok]
  by_cases eq : ct = expected
  · subst expected
    simp only [if_true, bne_self_eq_false, Bool.false_eq_true, if_false]
    rw [show select_ct_loop ⟨0#usize, constants.SHARED_SECRET_SIZE⟩ (packSeed key).to_slice
      (packSeed reject).to_slice (core.num.U8.wrapping_sub 0#u8 1#u8) (Array.repeat 32#usize 0#u8) =
      .ok (packSeed key) from selectBytes true key reject]
    simp only [bind_ok, core.hint.black_box, Models.Libcrux.U8.Insts.Libcrux_secretsZeroizationZeroize.zeroize]
  · have ne : (1#u8) ≠ 0#u8 := by decide
    simp only [if_neg eq, if_neg ne, bne_iff_ne.mpr (Ne.symm eq), if_true]
    rw [show select_ct_loop ⟨0#usize, constants.SHARED_SECRET_SIZE⟩ (packSeed key).to_slice
      (packSeed reject).to_slice (core.num.U8.wrapping_sub 1#u8 1#u8) (Array.repeat 32#usize 0#u8) =
      .ok (packSeed reject) from selectBytes false key reject]
    simp only [bind_ok, core.hint.black_box, Models.Libcrux.U8.Insts.Libcrux_secretsZeroizationZeroize.zeroize]

end MLKEM.Equivalence.Libcrux.Decapsulation
