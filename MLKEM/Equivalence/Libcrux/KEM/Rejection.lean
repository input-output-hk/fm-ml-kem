import MLKEM.Equivalence.Libcrux.KEM.Encapsulation
import MLKEM.Equivalence.Libcrux.KEM.SelectSecret

/-! Split all four fields as supplied, including a potentially inconsistent
stored digest. Derive the rejection secret from z and the received ciphertext. -/

namespace MLKEM.Equivalence.Libcrux.Decapsulation
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable KeyGeneration
open Matrix (K rankEq)

theorem splitField (s x : Slice U8) (ys : List U8) (n : Usize)
    (layout : s.val = x.val ++ ys) (len : x.val.length = n.val) :
    ∃ t, core.slice.Slice.split_at s n = .ok (x, t) ∧ t.val = ys := by
  have le : n.val ≤ s.length := by simp [Slice.length, layout, len]
  have rem : ys.length ≤ Usize.max := by have := s.property; rw [layout, List.length_append] at this; omega
  refine ⟨.from ys rem, ?_, Slice.from_val ..⟩
  rw [core.slice.Slice.split_at, dif_pos le]
  apply congrArg Result.ok
  apply Prod.ext <;> apply Slice.ext <;>
    simp [List.splitAt_eq, layout, ← len]

variable [p : Params]

theorem fields (s : PKVec) (pk : PublicKey) (dig z : Seed) :
    types.unpack_private_key (config p).privateSize (portable p).ekSize
      ((portable p).packDk (s, pk, dig, z)).value.to_slice =
    .ok ((pack s (config p).size).to_slice, ((portable p).packEk pk).value.to_slice,
      (packSeed dig).to_slice, (packSeed z).to_slice) := by
  let a := (pack s (config p).size).to_slice
  let b := ((portable p).packEk pk).value.to_slice
  let c := (packSeed dig).to_slice
  let d := (packSeed z).to_slice
  let src := ((portable p).packDk (s, pk, dig, z)).value.to_slice
  have layout : src.val = a.val ++ (b.val ++ (c.val ++ d.val)) := by
    simp only [src, a, b, c, d, Array.val_to_slice, Equivalence.Statements.Portable.packEk,
      Equivalence.Statements.Portable.packDk, packSeed, pack, Array.from_val]
    simp only [Vector.toList_append, List.map_append, List.append_assoc]
  obtain ⟨t, h₁, ht⟩ := splitField src a _ (config p).privateSize layout (by scalar_tac)
  obtain ⟨u, h₂, hu⟩ := splitField t b _ (portable p).ekSize ht (by scalar_tac)
  obtain ⟨v, h₃, hv⟩ := splitField u c _ 32#usize hu (by scalar_tac)
  have last : v = d := Slice.ext _ _ hv
  subst v
  unfold types.unpack_private_key constants.H_DIGEST_SIZE
  rw [h₁, bind_ok, uncurry_apply_pair, h₂, bind_ok, uncurry_apply_pair, h₃, bind_ok, uncurry_apply_pair]

def inputSize : Usize := match p.variant with
  | .mlkem512 => 800#usize
  | .mlkem768 => 1120#usize
  | .mlkem1024 => 1600#usize

theorem inputLen : inputSize.val = 32 + (portable p).ctSize.val := by
  rcases p with ⟨_ | _ | _⟩ <;> rfl

noncomputable def material (z : Seed) (ct : Ciphertext) : Equivalence.Statements.Buffer inputSize :=
  .from ((packSeed z).val ++ ((portable p).packCt ct).value.val) (by simp [inputLen])

theorem build (z : Seed) (ct : Ciphertext) :
    ∃ (a : Equivalence.Statements.Buffer inputSize) (s : Slice U8) (back : Slice U8 → Equivalence.Statements.Buffer inputSize),
      utils.into_padded_array inputSize (packSeed z).to_slice = .ok a ∧
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a { start := 32#usize } =
          .ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s ((portable p).packCt ct).value.to_slice =
        .ok ((portable p).packCt ct).value.to_slice ∧
      back ((portable p).packCt ct).value.to_slice = material z ct := by
  have n := inputLen
  have sp : utils.into_padded_array inputSize (packSeed z).to_slice
      ⦃ r => r.val.take 32 = (packSeed z).val ⦄ := by
    unfold utils.into_padded_array
    step as ⟨_, _, _, _, back⟩
    step as ⟨t, ht⟩
    rw [back, ht]
    have take := appendField (Array.repeat inputSize 0#u8).val (packSeed z).val 0 (by scalar_tac)
    simpa only [show (packSeed z).val.length = 32 by scalar_tac,
      Nat.zero_add, List.take_zero, List.nil_append, Array.val_to_slice] using take
  obtain ⟨a, pad, ha⟩ := spec_imp_exists sp
  let c := ((portable p).packCt ct).value
  have idx : core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a { start := 32#usize }
        ⦃ r => r.1.length = c.to_slice.length ∧ r.2 c.to_slice = material z ct ⦄ := by
    step as ⟨s, back, hs, hb⟩
    refine ⟨?_, ?_⟩
    · simp [Slice.length, hs, n]
    · apply Aeneas.Std.Array.ext
      rw [hb, Array.val_to_slice, material, Array.from_val]
      change a.val.setSlice! 32 c.val = (packSeed z).val ++ c.val
      have h := appendField a.val c.val 32 (by scalar_tac)
      rwa [List.take_of_length_le (by rw [List.length_setSlice!]; scalar_tac), ha] at h
  obtain ⟨⟨s, back⟩, eq, len, ok⟩ := spec_imp_exists idx
  have cp : core.slice.Slice.copy_from_slice core.marker.CopyU8 s c.to_slice
      ⦃ r => r = c.to_slice ⦄ := by
    change s.length = _ at len
    step as ⟨r, hr⟩
    exact hr
  obtain ⟨_, ret, rfl⟩ := spec_imp_exists cp
  exact ⟨_, _, _, pad, eq, ret, ok⟩

theorem reject [Keccak] (h : HashAgreement) (z : Seed) (ct : Ciphertext) :
    (hasher K).PRF 32#usize (material z ct).to_slice = .ok (packSeed (rejectKey z ct)) := by
  let dst := Array.repeat 32#usize 0#u8
  let src := (material z ct).to_slice
  have len : dst.to_slice.val.length = 32 := by scalar_tac
  have read : readBytes src = z.toList ++ ct.1.toList ++ ct.2.toList := by
    simp only [readBytes, src, material, Array.val_to_slice, Array.from_val, packSeed,
      Equivalence.Statements.Portable.packCt, pack]
    rw [← List.map_append, List.map_map, Vector.toList_append, List.append_assoc]
    exact List.map_id _
  obtain ⟨out, eq, bytes⟩ := h.shake dst.to_slice src
  rw [read, len] at bytes
  have size : out.val.length = (32#usize).val := by
    rw [bytes, List.length_map, Vector.length_toList]
    scalar_tac
  change hash_functions.portable.PRF 32#usize src = _
  simp only [hash_functions.portable.PRF, lift, Array.to_slice_mut, bind_ok, uncurry_apply_pair]
  rw [eq, bind_ok, Array.from_slice, dif_pos size]
  apply congrArg Result.ok
  apply Aeneas.Std.Array.ext
  simp only [Array.from_val, packSeed, pack]
  exact bytes

end MLKEM.Equivalence.Libcrux.Decapsulation
