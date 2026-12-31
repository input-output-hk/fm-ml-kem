import MLKEM.Equivalence.Libcrux.KEM.PrivateKey
import MLKEM.Equivalence.Libcrux.RustToPure
import MLKEM.Equivalence.Libcrux.Codecs.Keys.Pair

/-! The portable KEM key generator reduces to the packed K-PKE generator.
The wrapper splits the coins and constructs the secret key in wire order.
The zeroization lemmas concern only the functional Aeneas model. -/

namespace MLKEM.Equivalence.Libcrux
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP

namespace KeyGeneration
open MLKEM.Equivalence.Libcrux.Portable

noncomputable abbrev hasher := hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash
abbrev scheme := variant.MlKem.Insts.Libcrux_ml_kemVariantVariant

theorem wipe {n : Usize} (a : Buffer n) :
    Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
      Models.Libcrux.U8.Insts.Libcrux_secretsZeroizationZeroize a ⦃ _ => True ⦄ := by
  change Externals.clear (fun _ => .ok 0#u8) a ⦃ _ => True ⦄
  simp only [Externals.clear_const, spec_ok]

theorem appendField (xs ys : List U8) (i : Nat) (h : i+ys.length ≤ xs.length) :
    (xs.setSlice! i ys).take (i+ys.length) = xs.take i ++ ys := by
  simp only [List.setSlice!, min_eq_left (show ys.length ≤ xs.length-i by omega), List.take_length]
  have len : (xs.take i ++ ys).length = i+ys.length := by
    rw [List.length_append, List.length_take]; omega
  rw [← len, List.take_left]

variable [Keccak]

theorem serializeSecret (agree : Hash256Agreement) (k n : Usize)
    (sk pk z : Slice U8) (sz : z.val.length = 32)
    (len : n.val = sk.val.length + pk.val.length + 32 + 32) :
    ind_cca.serialize_kem_secret_key n (hasher k) sk pk z ⦃ out =>
      out.val = sk.val ++ pk.val ++ (packSeed (Keccak.sha3_256 (readBytes pk))).val ++ z.val ⦄ := by
  have h : (hasher k).H pk = .ok (packSeed (Keccak.sha3_256 (readBytes pk))) := hashWrapper agree pk
  unfold ind_cca.serialize_kem_secret_key ind_cca.serialize_kem_secret_key_mut
    constants.H_DIGEST_SIZE
  have l : n.val = sk.len.val + pk.len.val + 32 + 32 := len
  have zz : z.len.val = 32 := sz
  step*
  all_goals try solve | simp only [Slice.len_val, Slice.length] at *; omega
  change hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.H k pk = _ at h
  rw [h, bind_ok]
  step*
  all_goals try solve | simp only [Slice.len_val, Slice.length] at *; omega
  rw [s7_post2, s8_post]
  have six : s6.val.length = 32 := by rw [s6_post, s5_post]; scalar_tac
  simp only [Slice.len_val, Slice.length] at pointer_post pointer1_post
  have eq₀ : pointer.val = sk.val.length := by omega
  have eq₁ : pointer1.val = pointer.val + pk.val.length := by omega
  have eq₂ : i6.val = pointer1.val + s6.val.length := by omega
  have eq₃ : n.val = i6.val + z.val.length := by omega
  have last := appendField (index_mut_back2 s6).val z.val i6.val (by scalar_tac)
  rw [List.take_of_length_le (by rw [List.length_setSlice!]; scalar_tac)] at last
  rw [last, s4_post2, eq₂, appendField _ _ _ (by scalar_tac),
    s2_post2, s3_post, eq₁, appendField _ _ _ (by scalar_tac),
    s_post2, eq₀, s1_post, ← Nat.zero_add sk.val.length, appendField _ _ _ (by scalar_tac),
    s6_post, s5_post, Array.val_to_slice]
  rfl

omit [Keccak] in
theorem firstSeed (d z : Seed) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) (packCoins d z)
        { start := 0#usize, «end» := 32#usize } = .ok (packSeed d).to_slice := by
  suffices core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeUsizeSlice U8)) (packCoins d z)
        { start := 0#usize, «end» := 32#usize } ⦃ r => r = (packSeed d).to_slice ⦄ by
    obtain ⟨_, eq, rfl⟩ := spec_imp_exists this
    exact eq
  step as ⟨s, hs, _⟩
  apply Slice.ext
  rw [Array.val_to_slice] at hs
  change s.val = (packCoins d z).val.slice 0 32 at hs
  rw [Array.val_to_slice, packSeed, pack, Array.from_val]
  simp only [packCoins, pack, Array.from_val, Vector.toList_append, List.slice, List.drop_zero, Nat.sub_zero] at hs
  rw [hs, ← List.map_take]
  congr 1
  simp

omit [Keccak] in
theorem secondSeed (d z : Seed) :
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) (packCoins d z)
        { start := 32#usize } = .ok (packSeed z).to_slice := by
  suffices core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) (packCoins d z)
        { start := 32#usize } ⦃ r => r = (packSeed z).to_slice ⦄ by
    obtain ⟨_, eq, rfl⟩ := spec_imp_exists this
    exact eq
  step as ⟨s, hs, _⟩
  apply Slice.ext
  rw [Array.val_to_slice] at hs
  change s.val = (packCoins d z).val.drop 32 at hs
  rw [Array.val_to_slice, packSeed, pack, Array.from_val]
  simp only [packCoins, pack, Array.from_val, Vector.toList_append] at hs
  rw [hs, ← List.map_drop]
  congr 1
  simp

structure Config (p : Params) where
  rank : Usize
  privateSize : Usize
  eta : Usize
  randomSize : Usize
  size : 384 * @kvec p = privateSize.val

def config : (p : Params) → Config p
  | ⟨.mlkem512⟩ => ⟨2#usize, 768#usize, 3#usize, 192#usize, by change 768 = _; scalar_tac⟩
  | ⟨.mlkem768⟩ => ⟨3#usize, 1152#usize, 2#usize, 128#usize, by change 1152 = _; scalar_tac⟩
  | ⟨.mlkem1024⟩ => ⟨4#usize, 1536#usize, 2#usize, 128#usize, by change 1536 = _; scalar_tac⟩

variable [p : Params]

/-- Remaining key-generation obligation. Rust returns the secret component
first. The pure result returns the public key first. -/
def PkeKeygen : Prop :=
  HashAgreement → ∀ d : Seed,
    let cfg := config p
    ind_cpa.generate_keypair cfg.privateSize (portable p).ekSize cfg.eta cfg.randomSize
        ops (hasher cfg.rank) scheme (packSeed d).to_slice =
      rustResult (fun pair : PublicKey × PKVec =>
        (pack pair.2 cfg.size, ((portable p).packEk pair.1).value)) (Models.Functional.KPKE.keygen d)

theorem finish (hashes : Hash256Agreement) (sk : PKVec) (pk : PublicKey) (z : Seed) :
    ind_cca.serialize_kem_secret_key (portable p).dkSize (hasher (config p).rank)
      (pack sk (config p).size).to_slice ((portable p).packEk pk).value.to_slice
      (packSeed z).to_slice =
    .ok ((portable p).packDk (sk, pk, hPk pk, z)).value := by
  let a := pack sk (config p).size
  let b := ((portable p).packEk pk).value
  have ha : a.to_slice.val.length = 384*kvec := by rw [Array.val_to_slice]; exact a.property.trans (config p).size.symm
  have hb : b.to_slice.val.length = 384*kvec+32 := by rw [Array.val_to_slice]; exact b.property.trans (portable p).ekLength.symm
  have hz : (packSeed z).to_slice.val.length = 32 := by scalar_tac
  obtain ⟨out, eq, bytes⟩ := spec_imp_exists (serializeSecret hashes (config p).rank
    (portable p).dkSize a.to_slice b.to_slice (packSeed z).to_slice hz
    (by rw [ha, hb,← (portable p).dkLength]))
  have h : readBytes b.to_slice = pk.1.toList ++ pk.2.toList := by
    simp only [readBytes, Array.val_to_slice, b, Equivalence.Statements.Portable.packEk, pack, Array.from_val]
    rw [publicBytes, Vector.toList_append, List.map_map]
    exact List.map_id _
  rw [h] at bytes
  rw [eq]
  apply congrArg Result.ok
  apply Aeneas.Std.Array.ext
  rw [bytes]
  simp only [a, b, Equivalence.Statements.Portable.packEk, Equivalence.Statements.Portable.packDk, publicBytes,
    pack, packSeed, Array.val_to_slice, Array.from_val, Vector.toList_append, List.map_append, hPk]

/-- No termination hypothesis is needed. A divergent K-PKE computation
propagates through the wrapper before secret-key serialization. -/
theorem wrapperAt (hashes : HashAgreement) (d z : Seed)
    (inner :
      let cfg := config p
      ind_cpa.generate_keypair cfg.privateSize (portable p).ekSize cfg.eta cfg.randomSize
          ops (hasher cfg.rank) scheme (packSeed d).to_slice =
        rustResult (fun pair : PublicKey × PKVec =>
          (pack pair.2 cfg.size, ((portable p).packEk pair.1).value)) (Models.Functional.KPKE.keygen d)) :
    (portable p).keygen (packCoins d z) =
      rustResult (portable p).packPair (Models.Functional.keygen d z) := by
  let cfg := config p
  let api := portable p
  have entry : api.keygen (packCoins d z) = (do
      let result ← ind_cca.generate_keypair cfg.privateSize api.dkSize api.ekSize cfg.eta
        cfg.randomSize ops (hasher cfg.rank) scheme (packCoins d z)
      let _ ← Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
        Models.Libcrux.U8.Insts.Libcrux_secretsZeroizationZeroize (packCoins d z)
      .ok result) := by
    rcases p with ⟨_ | _ | _⟩ <;> rfl
  dsimp only at inner
  rw [entry]
  unfold ind_cca.generate_keypair constants.CPA_PKE_KEY_GENERATION_SEED_SIZE
  rw [firstSeed, bind_ok, secondSeed, bind_ok, inner]
  unfold Models.Functional.keygen
  cases Models.Functional.KPKE.keygen d with
  | none => simp only [rustResult, bind_div]; rfl
  | some pair =>
    obtain ⟨pk, sk⟩ := pair
    have clear {n : Usize} (a : Buffer n) := spec_imp_exists (wipe a)
    obtain ⟨_, ha, _⟩ := clear (pack sk cfg.size)
    obtain ⟨_, hb, _⟩ := clear ((portable p).packDk (sk, pk, hPk pk, z)).value
    obtain ⟨_, hc, _⟩ := clear (packCoins d z)
    simp only [rustResult, bind_ok, uncurry_apply_pair, lift,
      types.MlKemPrivateKey.Insts.CoreConvertFromArrayU8SIZE.from, hc]
    rw [finish hashes.h]
    simp only [ha, hb, bind_ok, types.MlKemPublicKey.Insts.CoreConvertFromArrayU8SIZE.from, types.MlKemKeyPair.from]
    rfl

theorem wrapper (h : PkeKeygen) (hashes : HashAgreement) (d z : Seed) :
    (portable p).keygen (packCoins d z) =
      rustResult (portable p).packPair (Models.Functional.keygen d z) :=
  wrapperAt hashes d z (h hashes d)

end KeyGeneration
end MLKEM.Equivalence.Libcrux
