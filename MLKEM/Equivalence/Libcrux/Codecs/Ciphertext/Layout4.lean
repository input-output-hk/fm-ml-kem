import MLKEM.Equivalence.Libcrux.Codecs.Ciphertext.BitLayout

/-! The extracted 4-bit packing and unpacking instructions agree
with each bit of the pure serialization. -/

namespace MLKEM.Equivalence.Libcrux.Layout
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing

theorem write4 (s : Slice I16) (f : Nat → Nat) (hs : s.val.length = 8)
    (hf : ∀ i < 8, s.val[i]! = lane 4 (f i)) :
    vector.portable.serialize.serialize_4_int s ⦃ r =>
      r.1 = octet (bits 4 8 0 f) ∧
      r.2.1 = octet (bits 4 8 8 f) ∧
      r.2.2.1 = octet (bits 4 8 16 f) ∧
      r.2.2.2 = octet (bits 4 8 24 f) ⦄ := by
  have op0 (x : U8) : x <<< 4#i32 =
      Result.ok (⟨x.bv <<< 4⟩ : U8) := rfl
  simp only [vector.portable.serialize.serialize_4_int, lift, bind_tc_ok,
    readAt s 0#usize (by scalar_tac) _ (hf 0 (by decide)),
    readAt s 1#usize (by scalar_tac) _ (hf 1 (by decide)),
    readAt s 2#usize (by scalar_tac) _ (hf 2 (by decide)),
    readAt s 3#usize (by scalar_tac) _ (hf 3 (by decide)),
    readAt s 4#usize (by scalar_tac) _ (hf 4 (by decide)),
    readAt s 5#usize (by scalar_tac) _ (hf 5 (by decide)),
    readAt s 6#usize (by scalar_tac) _ (hf 6 (by decide)),
    readAt s 7#usize (by scalar_tac) _ (hf 7 (by decide)),
    down, op0, spec_ok]
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    apply uEq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 8 at hi
    interval_cases i <;> simp [octetBv, laneBv, atOfNat, bitAt, -Nat.testBit_zero]

theorem read4 (s : Slice U8) (f : Nat → Nat) (hs : s.val.length = 4)
    (hf : ∀ i < 4, s.val[i]! = octet (f i)) :
    vector.portable.serialize.deserialize_4_int s ⦃ r =>
      r.1 = lane 4 (bits 8 4 0 f) ∧
      r.2.1 = lane 4 (bits 8 4 4 f) ∧
      r.2.2.1 = lane 4 (bits 8 4 8 f) ∧
      r.2.2.2.1 = lane 4 (bits 8 4 12 f) ∧
      r.2.2.2.2.1 = lane 4 (bits 8 4 16 f) ∧
      r.2.2.2.2.2.1 = lane 4 (bits 8 4 20 f) ∧
      r.2.2.2.2.2.2.1 = lane 4 (bits 8 4 24 f) ∧
      r.2.2.2.2.2.2.2 = lane 4 (bits 8 4 28 f) ⦄ := by
  have op0 (x : U8) : x >>> 4#i32 =
      Result.ok (⟨x.bv >>> 4⟩ : U8) := rfl
  simp only [vector.portable.serialize.deserialize_4_int, lift, bind_tc_ok,
    readAt s 0#usize (by scalar_tac) _ (hf 0 (by decide)),
    readAt s 1#usize (by scalar_tac) _ (hf 1 (by decide)),
    readAt s 2#usize (by scalar_tac) _ (hf 2 (by decide)),
    readAt s 3#usize (by scalar_tac) _ (hf 3 (by decide)),
    up, op0, spec_ok]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply iEq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 16 at hi
    interval_cases i <;> simp [octetBv, laneBv, atOfNat, bitAt, -Nat.testBit_zero] <;>
      simp [Nat.testBit_eq_decide_div_mod_eq]

end MLKEM.Equivalence.Libcrux.Layout
