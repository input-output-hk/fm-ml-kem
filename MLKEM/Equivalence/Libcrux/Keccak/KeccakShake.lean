import MLKEM.Equivalence.Libcrux.Keccak.KeccakPadding

/-! Compare post-squeeze states. The first call emits three blocks, and
each subsequent call permutes once before writing the next block. -/

namespace MLKEM.Equivalence.Libcrux.SHA3
open Aeneas Aeneas.Std Result MLKEM.Models.Libcrux.SHA3 generic_keccak Models.Gaudi Models.Gaudi.FIPS202 Equivalence.Statements
open MLKEM.Models.Libcrux.SHA3.portable.incremental

set_option maxRecDepth 8192
attribute [local instance] keccak

abbrev initialState : Models.Gaudi.State := Vector.replicate 25 0

theorem new_eq : KeccakState.new item = ok (encode initialState) := by
  rw [KeccakState.new, show item.zero = ok 0#u64 from rfl, bind_ok]
  rfl

theorem init_eq : shake128_init = ok ⟨encode initialState⟩ := by
  simp [shake128_init, new_eq]

def LoadFinal128 : Prop := ∀ input : Equivalence.Statements.ByteSlice, input.val.length = 34 →
  simd.portable.load_last 168#usize 31#u8 (encode initialState).st input 0#usize input.len =
    ok (encode (injectBlock initialState (padded 168 31 (readBytes input)))).st

def Store128 : Prop := ∀ (s : Models.Gaudi.State) (dst : Equivalence.Statements.ByteSlice) (off : Usize),
  off.val + 168 ≤ dst.val.length →
  ∃ out, simd.portable.store_block 168#usize (encode s).st dst off 168#usize = ok out ∧
    out.val.length = dst.val.length ∧
    out.val.take (off.val + 168) = dst.val.take off.val ++ (output 168 s).toList.map byte

theorem store128 : Store128 := by
  intro s dst off hf
  exact storeAligned s dst off 168#usize 168#usize (by decide) (by decide) hf

private theorem absorbed (h : LoadFinal128) (input : Equivalence.Statements.ByteSlice) (hi : input.val.length = 34) :
    shake128_absorb_final ⟨encode initialState⟩ input =
      ok ⟨encode (keccakF (absorb 168 31 (readBytes input)))⟩ := by
  rw [absorb_short (by simp [readBytes, hi])]
  have one : Aeneas.Std.Array.index_usize (Aeneas.Std.Array.make 1#usize [input] (by simp)) 0#usize = ok input := rfl
  simp [shake128_absorb_final, KeccakState.absorb_final,
    KeccakStateU641.Insts.Libcrux_sha3TraitsAbsorb1.load_last, one, h input hi]
  rw [show (⟨(encode (injectBlock initialState (padded 168 31 (readBytes input)))).st⟩ : State64) = encode (injectBlock initialState (padded 168 31 (readBytes input))) from rfl, keccakF_eq]
  rw [bind_ok]

private theorem mul_two :
    Usize.wrapping_mul 2#usize 168#usize = 336#usize := by
  apply UScalar.eq_of_val_eq
  change ((2#usize).bv * (168#usize).bv).toNat = 336
  rw [BitVec.toNat_mul, Nat.mod_eq_of_lt]
  · rfl
  · change 336 < 2 ^ System.Platform.numBits
    cases System.Platform.numBits_eq with
    | inl e | inr e => rw [e]; omega

private theorem next (h : Store128) (s : Models.Gaudi.State) (dst : Equivalence.Statements.ByteSlice) (hd : dst.val.length = 168) :
    ∃ out, shake128_squeeze_next_block ⟨encode s⟩ dst = ok (⟨encode (keccakF s)⟩,out) ∧
      out.val = (output 168 (keccakF s)).toList.map byte := by
  obtain ⟨out, ho, hl, hv⟩ := h (keccakF s) dst 0#usize (by simp [hd])
  refine ⟨out, ?_, ?_⟩
  · simp [shake128_squeeze_next_block, generic_keccak.portable.KeccakStateU641.squeeze_next_block,
      KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze, keccakF_eq, ho]
  · rw [List.take_of_length_le (by simp [hl, hd])] at hv
    simpa using hv

private theorem first (h : Store128) (s : Models.Gaudi.State) (dst : Equivalence.Statements.ByteSlice)
    (hd : dst.val.length = 504) :
    ∃ out, shake128_squeeze_first_three_blocks ⟨encode s⟩ dst =
        ok (⟨encode (keccakF (keccakF s))⟩,out) ∧
      out.val = ((output 168 s) ++ (output 168 (keccakF s)) ++
        (output 168 (keccakF (keccakF s)))).toList.map byte := by
  obtain ⟨a, ha, la, va⟩ := h s dst 0#usize (by simp [hd])
  obtain ⟨b, hb, lb, vb⟩ := h (keccakF s) a 168#usize (by simp [la, hd])
  obtain ⟨c, hc, lc, vc⟩ := h (keccakF (keccakF s)) b 336#usize (by simp [lb, la, hd])
  refine ⟨c, ?_, ?_⟩
  · simp [shake128_squeeze_first_three_blocks,
      generic_keccak.portable.KeccakStateU641.squeeze_first_three_blocks,
      KeccakStateU641.Insts.Libcrux_sha3TraitsSqueezeU64.squeeze, mul_two, lift, keccakF_eq, ha, hb, hc]
  · rw [List.take_of_length_le (by simp [lc, lb, la, hd])] at vc
    simp at va vb vc
    rw [Vector.toList_append, Vector.toList_append]
    simp [vc, vb, va]

theorem load128 : LoadFinal128 := by
  intro input hi
  have eq : input.len.val = 34 := by simpa using hi
  have h := loadLast initialState 31 (.inr rfl) 168#usize input 0#usize input.len
    (by decide) (by decide) (by simp [eq]) (by simp)
  simp at h
  exact h

theorem shake128_agreement : Shake128Agreement := by
  refine ⟨⟨encode initialState⟩, fun rs s => rs = ⟨encode s⟩, init_eq, ?_, ?_⟩
  · intro input dst hi hd
    obtain ⟨out, ho, hv⟩ := first store128 (keccakF (absorb 168 31 (readBytes input))) dst hd
    exact ⟨_, _, out, absorbed load128 input hi, ho, hv, rfl⟩
  · intro rs s dst hr hd
    change rs = ⟨encode s⟩ at hr
    subst rs
    obtain ⟨out, ho, hv⟩ := next store128 s dst hd
    exact ⟨_, out, ho, hv, rfl⟩

end MLKEM.Equivalence.Libcrux.SHA3
