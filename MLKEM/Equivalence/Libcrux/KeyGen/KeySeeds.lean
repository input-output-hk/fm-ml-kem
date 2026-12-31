import MLKEM.Equivalence.Libcrux.KeyGen.KeyGeneration

/-! The first step of K-PKE key generation hashes d followed by the
rank byte and splits the digest into the matrix and noise seeds. -/

namespace MLKEM.Equivalence.Libcrux.KeyGeneration
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP

variable [Keccak]

theorem hash512 (h : HashAgreement) (src : Slice U8) (k : Usize) :
    (hasher k).G src = .ok (pack (Keccak.sha3_512 (readBytes src)) (by scalar_tac)) := by
  let buf := Aeneas.Std.Array.repeat 64#usize 0#u8
  have hl : buf.to_slice.val.length = 64 := by scalar_tac
  obtain ⟨out, eq, bytes⟩ := h.g buf.to_slice src hl
  have len : out.val.length = (64#usize).val := by
    rw [bytes, List.length_map, Vector.length_toList]
    scalar_tac
  change hash_functions.portable.G src = _
  simp only [hash_functions.portable.G, lift, Array.to_slice_mut, bind_ok, uncurry_apply_pair]
  rw [eq, bind_ok]
  apply congrArg Result.ok
  apply Aeneas.Std.Array.ext
  rw [Array.from_slice_val _ _ len, bytes, pack, Array.from_val]

variable [p : Params]

theorem derive (h : HashAgreement) (d : Seed) :
    scheme.cpa_keygen_seed (hasher (config p).rank) (packSeed d).to_slice =
      .ok (pack (Keccak.sha3_512 (d.toList ++ [kvec.toUInt8])) (by scalar_tac)) := by
  suffices variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.cpa_keygen_seed
      (hasher (config p).rank) (packSeed d).to_slice ⦃ r =>
        r = pack (Keccak.sha3_512 (d.toList ++ [kvec.toUInt8])) (by scalar_tac) ⦄ by
    obtain ⟨_, eq, rfl⟩ := spec_imp_exists this
    exact eq
  unfold variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.cpa_keygen_seed
    constants.CPA_PKE_KEY_GENERATION_SEED_SIZE
  step*
  have hi : i = byte kvec.toUInt8 := by
    rw [i_post]
    rcases p with ⟨_ | _ | _⟩ <;> simp [config, kvec, byte, UScalar.cast]
  have input : readBytes s2 = d.toList ++ [kvec.toUInt8] := by
    have hs : s2.val = (d.toList ++ [kvec.toUInt8]).map byte := by
      rw [s2_post, Array.val_to_slice]
      rw [seed2_post, Array.set_val_eq, s_post2, s1_post, hi, Array.repeat_val]
      rw [Array.val_to_slice, packSeed, pack, Array.from_val]
      simp [List.setSlice!, List.set_append_right]
    unfold readBytes
    rw [hs, List.map_map]
    exact List.map_id _
  have g : hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.G
      (config p).rank s2 = .ok (pack (Keccak.sha3_512 (readBytes s2)) (by scalar_tac)) :=
    hash512 h s2 (config p).rank
  rw [g, input, bind_ok]
  step with wipe

omit p [Keccak] in
theorem splitDigest (digest : Bytes 64) :
    core.slice.Slice.split_at (pack digest (size := 64#usize) (by scalar_tac)).to_slice 32#usize =
      .ok ((packSeed (split64 digest).1).to_slice, (packSeed (split64 digest).2).to_slice) := by
  have halves : digest = (split64 digest).1 ++ (split64 digest).2 := by
    apply Vector.ext
    intro i hi
    rw [Vector.getElem_append]
    split
    · simp only [split64, Vector.getElem_ofFn, Packing.getD _ _ hi]
    · simp only [split64, Vector.getElem_ofFn, show 32+(i-32) = i by omega, Packing.getD _ _ hi]
  have hx : digest.toList = (split64 digest).1.toList ++ (split64 digest).2.toList := by
    rw [← Vector.toList_append, ← halves]
  unfold core.slice.Slice.split_at
  rw [dif_pos (by rw [Array.length_to_slice]; simp)]
  apply congrArg Result.ok
  apply Prod.ext <;> apply Slice.ext <;>
    simp [packSeed, pack, Array.to_slice, List.splitAt_eq, hx]


theorem splitSeeds (h : HashAgreement) (d : Seed) :
    (do
      let buf ← scheme.cpa_keygen_seed (hasher (config p).rank) (packSeed d).to_slice
      let s ← lift (Array.to_slice buf)
      core.slice.Slice.split_at s 32#usize) =
    .ok ((packSeed (gCoinsDS d).1).to_slice, (packSeed (gCoinsDS d).2).to_slice) := by
  rw [derive h d, bind_tc_ok, lift, bind_tc_ok]
  unfold gCoinsDS
  exact splitDigest _

end MLKEM.Equivalence.Libcrux.KeyGeneration
