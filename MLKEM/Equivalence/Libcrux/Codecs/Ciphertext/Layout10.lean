import MLKEM.Equivalence.Libcrux.Codecs.Ciphertext.BitLayout

/-! The extracted 10-bit packing and unpacking instructions agree
with each bit of the pure serialization. -/

namespace MLKEM.Equivalence.Libcrux.Layout
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing

theorem write10 (s : Slice I16) (f : Nat → Nat) (hs : s.val.length = 4)
    (hf : ∀ i < 4, s.val[i]! = lane 10 (f i)) :
    vector.portable.serialize.serialize_10_int s ⦃ r =>
      r.1 = octet (bits 10 8 0 f) ∧
      r.2.1 = octet (bits 10 8 8 f) ∧
      r.2.2.1 = octet (bits 10 8 16 f) ∧
      r.2.2.2.1 = octet (bits 10 8 24 f) ∧
      r.2.2.2.2 = octet (bits 10 8 32 f) ⦄ := by
  have op0 (x : U8) : x <<< 2#i32 =
      Result.ok (⟨x.bv <<< 2⟩ : U8) := rfl
  have op1 (x : I16) : x >>> 8#i32 =
      Result.ok (⟨x.bv.sshiftRight 8⟩ : I16) := rfl
  have op2 (x : U8) : x <<< 4#i32 =
      Result.ok (⟨x.bv <<< 4⟩ : U8) := rfl
  have op3 (x : I16) : x >>> 6#i32 =
      Result.ok (⟨x.bv.sshiftRight 6⟩ : I16) := rfl
  have op4 (x : U8) : x <<< 6#i32 =
      Result.ok (⟨x.bv <<< 6⟩ : U8) := rfl
  have op5 (x : I16) : x >>> 4#i32 =
      Result.ok (⟨x.bv.sshiftRight 4⟩ : I16) := rfl
  have op6 (x : I16) : x >>> 2#i32 =
      Result.ok (⟨x.bv.sshiftRight 2⟩ : I16) := rfl
  simp only [vector.portable.serialize.serialize_10_int, lift, bind_ok,
    readAt s 0#usize (by scalar_tac) _ (hf 0 (by decide)),
    readAt s 1#usize (by scalar_tac) _ (hf 1 (by decide)),
    readAt s 2#usize (by scalar_tac) _ (hf 2 (by decide)),
    readAt s 3#usize (by scalar_tac) _ (hf 3 (by decide)),
    down, op0, op1, op2, op3, op4, op5, op6, spec_ok]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply uEq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 8 at hi
    interval_cases i <;> simp [octetBv, laneBv, atOfNat, bitAt, -Nat.testBit_zero, atShift] <;>
      simp [Nat.testBit_eq_decide_div_mod_eq]

theorem read10 (s : Slice U8) (f : Nat → Nat) (hs : s.val.length = 10)
    (hf : ∀ i < 10, s.val[i]! = octet (f i)) :
    vector.portable.serialize.deserialize_10_int s ⦃ r =>
      r.1 = lane 10 (bits 8 10 0 f) ∧
      r.2.1 = lane 10 (bits 8 10 10 f) ∧
      r.2.2.1 = lane 10 (bits 8 10 20 f) ∧
      r.2.2.2.1 = lane 10 (bits 8 10 30 f) ∧
      r.2.2.2.2.1 = lane 10 (bits 8 10 40 f) ∧
      r.2.2.2.2.2.1 = lane 10 (bits 8 10 50 f) ∧
      r.2.2.2.2.2.2.1 = lane 10 (bits 8 10 60 f) ∧
      r.2.2.2.2.2.2.2 = lane 10 (bits 8 10 70 f) ⦄ := by
  have op0 (x : I16) : x <<< 8#i32 =
      Result.ok (⟨x.bv <<< 8⟩ : I16) := rfl
  have op1 (x : I16) : x <<< 6#i32 =
      Result.ok (⟨x.bv <<< 6⟩ : I16) := rfl
  have op2 (x : I16) : x >>> 2#i32 =
      Result.ok (⟨x.bv.sshiftRight 2⟩ : I16) := rfl
  have op3 (x : I16) : x <<< 4#i32 =
      Result.ok (⟨x.bv <<< 4⟩ : I16) := rfl
  have op4 (x : I16) : x >>> 4#i32 =
      Result.ok (⟨x.bv.sshiftRight 4⟩ : I16) := rfl
  have op5 (x : I16) : x <<< 2#i32 =
      Result.ok (⟨x.bv <<< 2⟩ : I16) := rfl
  have op6 (x : I16) : x >>> 6#i32 =
      Result.ok (⟨x.bv.sshiftRight 6⟩ : I16) := rfl
  simp only [vector.portable.serialize.deserialize_10_int, lift, bind_ok,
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
    Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_i16,
    libcrux_secrets.traits.Declassify.Blanket.declassify,
    libcrux_secrets.traits.Classify.Blanket.classify, up, op0, op1, op2, op3, op4, op5, op6, spec_ok]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply iEq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 16 at hi
    interval_cases i <;> simp [octetBv, laneBv, atOfNat, bitAt, -Nat.testBit_zero, atShift] <;>
      simp [Nat.testBit_eq_decide_div_mod_eq]

end MLKEM.Equivalence.Libcrux.Layout
