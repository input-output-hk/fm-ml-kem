import Zswap.Equivalence.Libcrux.Codecs.Ciphertext.BitLayout

/-! The extracted 11-bit packing and unpacking instructions agree
with each bit of the pure serialization. -/

namespace Zswap.Equivalence.Libcrux.Layout
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing

theorem write11 (s : Slice I16) (f : Nat → Nat) (hs : s.val.length = 8)
    (hf : ∀ i < 8, s.val[i]! = lane 11 (f i)) :
    vector.portable.serialize.serialize_11_int s ⦃ r =>
      r.1 = octet (bits 11 8 0 f) ∧
      r.2.1 = octet (bits 11 8 8 f) ∧
      r.2.2.1 = octet (bits 11 8 16 f) ∧
      r.2.2.2.1 = octet (bits 11 8 24 f) ∧
      r.2.2.2.2.1 = octet (bits 11 8 32 f) ∧
      r.2.2.2.2.2.1 = octet (bits 11 8 40 f) ∧
      r.2.2.2.2.2.2.1 = octet (bits 11 8 48 f) ∧
      r.2.2.2.2.2.2.2.1 = octet (bits 11 8 56 f) ∧
      r.2.2.2.2.2.2.2.2.1 = octet (bits 11 8 64 f) ∧
      r.2.2.2.2.2.2.2.2.2.1 = octet (bits 11 8 72 f) ∧
      r.2.2.2.2.2.2.2.2.2.2 = octet (bits 11 8 80 f) ⦄ := by
  have op0 (x : U8) : x <<< 3#i32 =
      Result.ok (⟨x.bv <<< 3⟩ : U8) := rfl
  have op1 (x : I16) : x >>> 8#i32 =
      Result.ok (⟨x.bv.sshiftRight 8⟩ : I16) := rfl
  have op2 (x : U8) : x <<< 6#i32 =
      Result.ok (⟨x.bv <<< 6⟩ : U8) := rfl
  have op3 (x : I16) : x >>> 5#i32 =
      Result.ok (⟨x.bv.sshiftRight 5⟩ : I16) := rfl
  have op4 (x : I16) : x >>> 2#i32 =
      Result.ok (⟨x.bv.sshiftRight 2⟩ : I16) := rfl
  have op5 (x : U8) : x <<< 1#i32 =
      Result.ok (⟨x.bv <<< 1⟩ : U8) := rfl
  have op6 (x : I16) : x >>> 10#i32 =
      Result.ok (⟨x.bv.sshiftRight 10⟩ : I16) := rfl
  have op7 (x : U8) : x <<< 4#i32 =
      Result.ok (⟨x.bv <<< 4⟩ : U8) := rfl
  have op8 (x : I16) : x >>> 7#i32 =
      Result.ok (⟨x.bv.sshiftRight 7⟩ : I16) := rfl
  have op9 (x : U8) : x <<< 7#i32 =
      Result.ok (⟨x.bv <<< 7⟩ : U8) := rfl
  have op10 (x : I16) : x >>> 4#i32 =
      Result.ok (⟨x.bv.sshiftRight 4⟩ : I16) := rfl
  have op11 (x : I16) : x >>> 1#i32 =
      Result.ok (⟨x.bv.sshiftRight 1⟩ : I16) := rfl
  have op12 (x : U8) : x <<< 2#i32 =
      Result.ok (⟨x.bv <<< 2⟩ : U8) := rfl
  have op13 (x : I16) : x >>> 9#i32 =
      Result.ok (⟨x.bv.sshiftRight 9⟩ : I16) := rfl
  have op14 (x : U8) : x <<< 5#i32 =
      Result.ok (⟨x.bv <<< 5⟩ : U8) := rfl
  have op15 (x : I16) : x >>> 6#i32 =
      Result.ok (⟨x.bv.sshiftRight 6⟩ : I16) := rfl
  have op16 (x : I16) : x >>> 3#i32 =
      Result.ok (⟨x.bv.sshiftRight 3⟩ : I16) := rfl
  simp only [vector.portable.serialize.serialize_11_int, lift, bind_tc_ok,
    readAt s 0#usize (by scalar_tac) _ (hf 0 (by decide)),
    readAt s 1#usize (by scalar_tac) _ (hf 1 (by decide)),
    readAt s 2#usize (by scalar_tac) _ (hf 2 (by decide)),
    readAt s 3#usize (by scalar_tac) _ (hf 3 (by decide)),
    readAt s 4#usize (by scalar_tac) _ (hf 4 (by decide)),
    readAt s 5#usize (by scalar_tac) _ (hf 5 (by decide)),
    readAt s 6#usize (by scalar_tac) _ (hf 6 (by decide)),
    readAt s 7#usize (by scalar_tac) _ (hf 7 (by decide)),
    down, op0, op1, op2, op3, op4, op5, op6, op7, op8, op9, op10, op11, op12, op13, op14, op15, op16, spec_ok]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply uEq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 8 at hi
    interval_cases i <;> simp [octetBv, laneBv, atOfNat, bitAt, -Nat.testBit_zero, atShift] <;>
      simp [Nat.testBit_eq_decide_div_mod_eq]

theorem read11 (s : Slice U8) (f : Nat → Nat) (hs : s.val.length = 11)
    (hf : ∀ i < 11, s.val[i]! = octet (f i)) :
    vector.portable.serialize.deserialize_11_int s ⦃ r =>
      r.1 = lane 11 (bits 8 11 0 f) ∧
      r.2.1 = lane 11 (bits 8 11 11 f) ∧
      r.2.2.1 = lane 11 (bits 8 11 22 f) ∧
      r.2.2.2.1 = lane 11 (bits 8 11 33 f) ∧
      r.2.2.2.2.1 = lane 11 (bits 8 11 44 f) ∧
      r.2.2.2.2.2.1 = lane 11 (bits 8 11 55 f) ∧
      r.2.2.2.2.2.2.1 = lane 11 (bits 8 11 66 f) ∧
      r.2.2.2.2.2.2.2 = lane 11 (bits 8 11 77 f) ⦄ := by
  have op0 (x : I16) : x <<< 8#i32 =
      Result.ok (⟨x.bv <<< 8⟩ : I16) := rfl
  have op1 (x : I16) : x <<< 5#i32 =
      Result.ok (⟨x.bv <<< 5⟩ : I16) := rfl
  have op2 (x : I16) : x >>> 3#i32 =
      Result.ok (⟨x.bv.sshiftRight 3⟩ : I16) := rfl
  have op3 (x : I16) : x <<< 10#i32 =
      Result.ok (⟨x.bv <<< 10⟩ : I16) := rfl
  have op4 (x : I16) : x <<< 2#i32 =
      Result.ok (⟨x.bv <<< 2⟩ : I16) := rfl
  have op5 (x : I16) : x >>> 6#i32 =
      Result.ok (⟨x.bv.sshiftRight 6⟩ : I16) := rfl
  have op6 (x : I16) : x <<< 7#i32 =
      Result.ok (⟨x.bv <<< 7⟩ : I16) := rfl
  have op7 (x : I16) : x >>> 1#i32 =
      Result.ok (⟨x.bv.sshiftRight 1⟩ : I16) := rfl
  have op8 (x : I16) : x <<< 4#i32 =
      Result.ok (⟨x.bv <<< 4⟩ : I16) := rfl
  have op9 (x : I16) : x >>> 4#i32 =
      Result.ok (⟨x.bv.sshiftRight 4⟩ : I16) := rfl
  have op10 (x : I16) : x <<< 9#i32 =
      Result.ok (⟨x.bv <<< 9⟩ : I16) := rfl
  have op11 (x : I16) : x <<< 1#i32 =
      Result.ok (⟨x.bv <<< 1⟩ : I16) := rfl
  have op12 (x : I16) : x >>> 7#i32 =
      Result.ok (⟨x.bv.sshiftRight 7⟩ : I16) := rfl
  have op13 (x : I16) : x <<< 6#i32 =
      Result.ok (⟨x.bv <<< 6⟩ : I16) := rfl
  have op14 (x : I16) : x >>> 2#i32 =
      Result.ok (⟨x.bv.sshiftRight 2⟩ : I16) := rfl
  have op15 (x : I16) : x <<< 3#i32 =
      Result.ok (⟨x.bv <<< 3⟩ : I16) := rfl
  have op16 (x : I16) : x >>> 5#i32 =
      Result.ok (⟨x.bv.sshiftRight 5⟩ : I16) := rfl
  simp only [vector.portable.serialize.deserialize_11_int, lift, bind_tc_ok,
    readAt s 0#usize (by scalar_tac) _ (hf 0 (by decide)),
    readAt s 1#usize (by scalar_tac) _ (hf 1 (by decide)),
    readAt s 2#usize (by scalar_tac) _ (hf 2 (by decide)),
    readAt s 3#usize (by scalar_tac) _ (hf 3 (by decide)),
    readAt s 4#usize (by scalar_tac) _ (hf 4 (by decide)),
    readAt s 5#usize (by scalar_tac) _ (hf 5 (by decide)),
    readAt s 6#usize (by scalar_tac) _ (hf 6 (by decide)),
    readAt s 7#usize (by scalar_tac) _ (hf 7 (by decide)),
    readAt s 8#usize (by scalar_tac) _ (hf 8 (by decide)),
    readAt s 9#usize (by scalar_tac) _ (hf 9 (by decide)),
    readAt s 10#usize (by scalar_tac) _ (hf 10 (by decide)),
    up, op0, op1, op2, op3, op4, op5, op6, op7, op8, op9, op10, op11, op12, op13, op14, op15, op16, spec_ok]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply iEq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 16 at hi
    interval_cases i <;> simp [octetBv, laneBv, atOfNat, bitAt, -Nat.testBit_zero, atShift] <;>
      simp [Nat.testBit_eq_decide_div_mod_eq]

end Zswap.Equivalence.Libcrux.Layout
