import MLKEM.Equivalence.Libcrux.PKE.Encryption

/-! The encapsulation wrapper hashes the input key bytes, splits the
SHA3-512 digest, and uses the first half unchanged as the shared secret. -/

namespace MLKEM.Equivalence.Libcrux.Encryption
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable KeyGeneration
open Matrix (K rankEq)

variable [p : Params]

omit p in
theorem entropy (k : Usize) (m : Seed) :
    scheme.entropy_preprocess (hasher k) (packSeed m).to_slice = .ok (packSeed m) := by
  suffices variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.entropy_preprocess
      (hasher k) (packSeed m).to_slice ⦃ r => r = packSeed m ⦄ by
    obtain ⟨_, eq, rfl⟩ := spec_imp_exists this
    exact eq
  unfold variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.entropy_preprocess
  step*
  apply Aeneas.Std.Array.ext
  rw [to_slice_mut_back_post, s1_post, Array.from_slice_val _ _ (by scalar_tac), Array.val_to_slice]

omit p in
theorem kdf {n : Usize} (k : Usize) (m : Seed) (ct : Equivalence.Statements.Buffer n) :
    scheme.kdf (hasher k) (packSeed m).to_slice ct = .ok (packSeed m) :=
  entropy k m

omit p in
theorem pad64 (m : Seed) :
    ∃ a : Equivalence.Statements.Buffer 64#usize, utils.into_padded_array 64#usize (packSeed m).to_slice = .ok a ∧
      a.val.take 32 = m.toList.map byte := by
  apply spec_imp_exists (P := fun (a : Equivalence.Statements.Buffer 64#usize) => a.val.take 32 = m.toList.map byte)
  unfold utils.into_padded_array
  step as ⟨_, _, _, _, back⟩
  step as ⟨t, ht⟩
  rw [back, ht]
  simp [packSeed, pack, Array.to_slice, List.setSlice!, Array.repeat_val]

variable [Keccak]

theorem publicHash (h : Hash256Agreement) (pk : PublicKey) :
    (hasher K).H ((portable p).packEk pk).value.to_slice = .ok (packSeed (hPk pk)) := by
  have eq := hashWrapper h ((portable p).packEk pk).value.to_slice
  have src : readBytes ((portable p).packEk pk).value.to_slice = pk.1.toList ++ pk.2.toList := by
    simp only [readBytes, Array.val_to_slice, Equivalence.Statements.Portable.packEk, pack, Array.from_val]
    rw [publicBytes, Vector.toList_append, List.map_map]
    exact List.map_id _
  rw [src] at eq
  exact eq

omit p in
theorem derive (h : HashAgreement) (k : Usize) (m dig : Seed) :
    (hasher k).G (packCoins m dig).to_slice =
      .ok (pack (Keccak.sha3_512 (m.toList ++ dig.toList)) (by scalar_tac)) := by
  have eq := hash512 h (packCoins m dig).to_slice k
  have src : readBytes (packCoins m dig).to_slice = m.toList ++ dig.toList := by
    simp only [readBytes, Array.val_to_slice, packCoins, pack, Array.from_val]
    rw [Vector.toList_append, List.map_map]
    exact List.map_id _
  rw [src] at eq
  exact eq

omit p [Keccak] in
theorem suffix (m dig : Seed) (a : Equivalence.Statements.Buffer 64#usize)
    (ha : a.val.take 32 = m.toList.map byte) :
    ∃ (s : Slice U8) (back : Slice U8 → Equivalence.Statements.Buffer 64#usize),
      core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a { start := 32#usize } =
          .ok (s, back) ∧
      core.slice.Slice.copy_from_slice core.marker.CopyU8 s (packSeed dig).to_slice =
        .ok (packSeed dig).to_slice ∧
      back (packSeed dig).to_slice = packCoins m dig := by
  have sp : core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) a { start := 32#usize }
        ⦃ r => r.1.length = 32 ∧ r.2 (packSeed dig).to_slice = packCoins m dig ⦄ := by
    step as ⟨s, back, hs, hb⟩
    refine ⟨by scalar_tac, ?_⟩
    apply Aeneas.Std.Array.ext
    rw [hb]
    simp [List.setSlice!, packCoins, pack, packSeed, Array.val_to_slice, Array.from_val, ha, ← List.map_take]
    change _ = (m ++ dig).toList.map byte
    rw [Vector.toList_append, List.map_append, List.take_of_length_le (by simp)]
  obtain ⟨⟨s, back⟩, eq, len, ok⟩ := spec_imp_exists sp
  have cp : core.slice.Slice.copy_from_slice core.marker.CopyU8 s (packSeed dig).to_slice
      ⦃ r => r = (packSeed dig).to_slice ⦄ := by
    change s.length = 32 at len
    step as ⟨r, hr⟩
    exact hr
  obtain ⟨_, ret, rfl⟩ := spec_imp_exists cp
  exact ⟨_, _, eq, ret, ok⟩

theorem wrapperAt (h : HashAgreement) (pk : PublicKey) (m : Seed)
    (inner : ∀ coins : Seed,
      encrypt ((portable p).packEk pk).value.to_slice (packSeed m) (packSeed coins).to_slice =
        rustResult (fun c => ((portable p).packCt c).value) (Models.Functional.KPKE.encrypt pk m coins)) :
    (portable p).encaps ((portable p).packEk pk) (packSeed m) =
      rustResult (fun out => ((portable p).packCt out.1, packSeed out.2)) (Models.Functional.encapsulate pk m) := by
  let api := portable p
  let cfg := config p
  have entry : api.encaps (api.packEk pk) (packSeed m) = (do
      let result ← ind_cca.encapsulate api.ctSize cfg.privateSize sizes.c1 sizes.c2
        sizes.u sizes.v sizes.block cfg.eta cfg.randomSize 2#usize 128#usize ops (hasher K)
        scheme (api.packEk pk) (packSeed m)
      let _ ← Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
        Models.Libcrux.U8.Insts.Libcrux_secretsZeroizationZeroize (packSeed m)
      .ok result) := by
    rcases p with ⟨_ | _ | _⟩ <;> rfl
  obtain ⟨a, pad, ha⟩ := pad64 m
  obtain ⟨s, back, hs, cp, put⟩ := suffix m (hPk pk) a ha
  have pub := publicHash h.h pk
  have digest := derive h K m (hPk pk)
  rw [entry]
  unfold ind_cca.encapsulate constants.H_DIGEST_SIZE constants.SHARED_SECRET_SIZE
  rw [show lift (packSeed m).to_slice = Result.ok (packSeed m).to_slice by rfl, bind_ok,
    entropy, bind_ok]
  simp only [lift, bind_ok, pad, hs, types.MlKemPublicKey.as_slice]
  change hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.H K
    (api.packEk pk).value.to_slice = _ at pub
  change hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.G K
    (packCoins m (hPk pk)).to_slice = _ at digest
  simp only [uncurry_apply_pair]
  rw [pub]
  simp only [cp, put, digest, bind_ok, splitDigest, uncurry_apply_pair]
  have clear {n : Usize} (a : Equivalence.Statements.Buffer n) := spec_imp_exists (wipe a)
  obtain ⟨_, hm, _⟩ := clear (packSeed m)
  obtain ⟨_, hc, _⟩ := clear (packCoins m (hPk pk))
  obtain ⟨_, hd, _⟩ := clear (pack (Keccak.sha3_512 (m.toList ++ (hPk pk).toList))
    (size := 64#usize) (by scalar_tac))
  unfold Models.Functional.encapsulate gMhpk
  generalize split64 (Keccak.sha3_512 (m.toList ++ (hPk pk).toList)) = kr
  obtain ⟨key, coins⟩ := kr
  have enc := inner coins
  unfold encrypt at enc
  dsimp only
  rw [enc]
  cases Models.Functional.KPKE.encrypt pk m coins with
  | none => rw [rustResult, bind_div, bind_div]; rfl
  | some ct =>
    have hk : variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.kdf
        (hasher K) (packSeed key).to_slice ((portable p).packCt ct).value = _ :=
      kdf K key ((portable p).packCt ct).value
    simp only [rustResult, hk, hm, hc, hd, bind_ok,
      types.MlKemCiphertext.Insts.CoreConvertFromArrayU8SIZE.from]
    rfl

theorem wrapper (correct : EncryptSpec) (h : HashAgreement) (pk : PublicKey) (m : Seed) :
    (portable p).encaps ((portable p).packEk pk) (packSeed m) =
      rustResult (fun out => ((portable p).packCt out.1, packSeed out.2)) (Models.Functional.encapsulate pk m) :=
  wrapperAt h pk m (correct h pk m)

theorem encapsulate (correct : CoreSpec) : Encapsulate := by
  intro h api pk m
  exact agreeViaPure (wrapper (fromCore correct) h pk m) (gaudiToPure.encapsulate pk m)

theorem encryptDiverges (h : Shake128Agreement) (pk : PublicKey) (m r : Seed)
    (div : Models.Functional.matrix pk.2 true = none) :
    encrypt ((portable p).packEk pk).value.to_slice (packSeed m) (packSeed r).to_slice = .div := by
  have pre := unpackKey h pk
  rw [div] at pre
  unfold unpack at pre
  unfold encrypt ind_cpa.encrypt
  rw [pre, bind_div]

theorem encapsDiverges (h : HashAgreement) (pk : PublicKey) (m : Seed)
    (div : Models.Functional.matrix pk.2 true = none) :
    (portable p).encaps ((portable p).packEk pk) (packSeed m) = Result.div ∧
    GaudisCrypt.procedureDenotation (GaudisCrypt.Module.Proc.procedure MLKEM.encaps_internal)
      (pk, m) = ⊥ := by
  have noCt (r : Seed) : Models.Functional.KPKE.encrypt pk m r = none := by
    unfold Models.Functional.KPKE.encrypt
    rw [div]
    rfl
  have pureEq : Models.Functional.encapsulate pk m = none := by
    unfold Models.Functional.encapsulate
    generalize gMhpk _ _ = kr
    obtain ⟨key, coins⟩ := kr
    dsimp only
    rw [noCt]
    rfl
  have ret := wrapperAt h pk m (fun r => by rw [noCt]; exact encryptDiverges h.xof pk m r div)
  rw [pureEq] at ret
  exact ⟨ret, by rw [gaudiToPure.encapsulate, pureEq]; rfl⟩

end MLKEM.Equivalence.Libcrux.Encryption
