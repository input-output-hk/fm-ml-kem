import Zswap.Equivalence.Libcrux.Codecs.Ciphertext.BitLayout

/-! The extracted 5-bit packing and unpacking instructions agree
with each bit of the pure serialization. -/

namespace Zswap.Equivalence.Libcrux.Layout
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing

theorem write5 (s : Slice I16) (f : Nat → Nat) (hs : s.val.length = 8)
    (hf : ∀ i < 8, s.val[i]! = lane 5 (f i)) :
    vector.portable.serialize.serialize_5_int s ⦃ r =>
      r.1 = octet (bits 5 8 0 f) ∧
      r.2.1 = octet (bits 5 8 8 f) ∧
      r.2.2.1 = octet (bits 5 8 16 f) ∧
      r.2.2.2.1 = octet (bits 5 8 24 f) ∧
      r.2.2.2.2 = octet (bits 5 8 32 f) ⦄ := by
  have op0 (x : I16) : x <<< 5#i32 =
      Result.ok (⟨x.bv <<< 5⟩ : I16) := rfl
  have op1 (x : I16) : x >>> 3#i32 =
      Result.ok (⟨x.bv.sshiftRight 3⟩ : I16) := rfl
  have op2 (x : I16) : x <<< 2#i32 =
      Result.ok (⟨x.bv <<< 2⟩ : I16) := rfl
  have op3 (x : I16) : x <<< 7#i32 =
      Result.ok (⟨x.bv <<< 7⟩ : I16) := rfl
  have op4 (x : I16) : x >>> 1#i32 =
      Result.ok (⟨x.bv.sshiftRight 1⟩ : I16) := rfl
  have op5 (x : I16) : x <<< 4#i32 =
      Result.ok (⟨x.bv <<< 4⟩ : I16) := rfl
  have op6 (x : I16) : x >>> 4#i32 =
      Result.ok (⟨x.bv.sshiftRight 4⟩ : I16) := rfl
  have op7 (x : I16) : x <<< 1#i32 =
      Result.ok (⟨x.bv <<< 1⟩ : I16) := rfl
  have op8 (x : I16) : x <<< 6#i32 =
      Result.ok (⟨x.bv <<< 6⟩ : I16) := rfl
  have op9 (x : I16) : x >>> 2#i32 =
      Result.ok (⟨x.bv.sshiftRight 2⟩ : I16) := rfl
  have op10 (x : I16) : x <<< 3#i32 =
      Result.ok (⟨x.bv <<< 3⟩ : I16) := rfl
  simp only [vector.portable.serialize.serialize_5_int, lift, bind_tc_ok,
    readAt s 0#usize (by scalar_tac) _ (hf 0 (by decide)),
    readAt s 1#usize (by scalar_tac) _ (hf 1 (by decide)),
    readAt s 2#usize (by scalar_tac) _ (hf 2 (by decide)),
    readAt s 3#usize (by scalar_tac) _ (hf 3 (by decide)),
    readAt s 4#usize (by scalar_tac) _ (hf 4 (by decide)),
    readAt s 5#usize (by scalar_tac) _ (hf 5 (by decide)),
    readAt s 6#usize (by scalar_tac) _ (hf 6 (by decide)),
    readAt s 7#usize (by scalar_tac) _ (hf 7 (by decide)),
    down, op0, op1, op2, op3, op4, op5, op6, op7, op8, op9, op10, spec_ok]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply uEq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 8 at hi
    interval_cases i <;> simp [octetBv, laneBv, atOfNat, bitAt, -Nat.testBit_zero, atShift]

theorem read5 (s : Slice U8) (f : Nat → Nat) (hs : s.val.length = 5)
    (hf : ∀ i < 5, s.val[i]! = octet (f i)) :
    vector.portable.serialize.deserialize_5_int s ⦃ r =>
      r.1 = lane 5 (bits 8 5 0 f) ∧
      r.2.1 = lane 5 (bits 8 5 5 f) ∧
      r.2.2.1 = lane 5 (bits 8 5 10 f) ∧
      r.2.2.2.1 = lane 5 (bits 8 5 15 f) ∧
      r.2.2.2.2.1 = lane 5 (bits 8 5 20 f) ∧
      r.2.2.2.2.2.1 = lane 5 (bits 8 5 25 f) ∧
      r.2.2.2.2.2.2.1 = lane 5 (bits 8 5 30 f) ∧
      r.2.2.2.2.2.2.2 = lane 5 (bits 8 5 35 f) ⦄ := by
  have op0 (x : U8) : x <<< 3#i32 =
      Result.ok (⟨x.bv <<< 3⟩ : U8) := rfl
  have op1 (x : U8) : x >>> 5#i32 =
      Result.ok (⟨x.bv >>> 5⟩ : U8) := rfl
  have op2 (x : U8) : x >>> 2#i32 =
      Result.ok (⟨x.bv >>> 2⟩ : U8) := rfl
  have op3 (x : U8) : x <<< 1#i32 =
      Result.ok (⟨x.bv <<< 1⟩ : U8) := rfl
  have op4 (x : U8) : x >>> 7#i32 =
      Result.ok (⟨x.bv >>> 7⟩ : U8) := rfl
  have op5 (x : U8) : x <<< 4#i32 =
      Result.ok (⟨x.bv <<< 4⟩ : U8) := rfl
  have op6 (x : U8) : x >>> 4#i32 =
      Result.ok (⟨x.bv >>> 4⟩ : U8) := rfl
  have op7 (x : U8) : x >>> 1#i32 =
      Result.ok (⟨x.bv >>> 1⟩ : U8) := rfl
  have op8 (x : U8) : x <<< 2#i32 =
      Result.ok (⟨x.bv <<< 2⟩ : U8) := rfl
  have op9 (x : U8) : x >>> 6#i32 =
      Result.ok (⟨x.bv >>> 6⟩ : U8) := rfl
  have op10 (x : U8) : x >>> 3#i32 =
      Result.ok (⟨x.bv >>> 3⟩ : U8) := rfl
  simp only [vector.portable.serialize.deserialize_5_int, lift, bind_tc_ok,
    readAt s 0#usize (by scalar_tac) _ (hf 0 (by decide)),
    readAt s 1#usize (by scalar_tac) _ (hf 1 (by decide)),
    readAt s 2#usize (by scalar_tac) _ (hf 2 (by decide)),
    readAt s 3#usize (by scalar_tac) _ (hf 3 (by decide)),
    readAt s 4#usize (by scalar_tac) _ (hf 4 (by decide)),
    up, op0, op1, op2, op3, op4, op5, op6, op7, op8, op9, op10, spec_ok]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply iEq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 16 at hi
    interval_cases i <;> simp [octetBv, laneBv, atOfNat, bitAt, -Nat.testBit_zero] <;>
      simp [Nat.testBit_eq_decide_div_mod_eq]

end Zswap.Equivalence.Libcrux.Layout
