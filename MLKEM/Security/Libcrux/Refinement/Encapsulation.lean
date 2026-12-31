import MLKEM.Security.Libcrux.Refinement.RustHash

/-! A reply at the exact 64-byte query suffices for the extracted
encapsulation call. No assumption on any other G input is needed. -/

namespace MLKEM.Security.Libcrux
open Models.Gaudi Equivalence.Statements Models.Libcrux MLKEM.Equivalence MLKEM.Equivalence.Libcrux Aeneas Aeneas.Std WP
open Equivalence.Libcrux.Portable Equivalence.Libcrux.KeyGeneration Equivalence.Libcrux.Decapsulation
open Equivalence.Libcrux.Matrix (K)
open Equivalence.Libcrux.Encryption (sizes)
variable [p : Params]

open Equivalence.Libcrux.Encryption (pad64 suffix publicHash entropy kdf)

omit p in
theorem entropyG (g : DigestFn) (k : Usize) (m : Seed) :
    scheme.entropy_preprocess (withG g k) (packSeed m).to_slice = .ok (packSeed m) :=
  entropy k m

variable [Keccak]

theorem encaps_reply (h : HashAgreement) (pk : PublicKey) (m : Seed)
    (g : DigestFn) (reply : Bytes 64)
    (digest : g (packCoins m (hPk pk)).to_slice = .ok (pack reply (by scalar_tac))) :
    encapsWith g ((portable p).packEk pk) (packSeed m) =
      rustResult (fun out : Ciphertext × Seed => ((portable p).packCt out.1, packSeed out.2))
        (do let ct ← Models.Functional.KPKE.encrypt pk m (split64 reply).2
            pure (ct, (split64 reply).1)) := by
  let api := portable p
  change (withG g K).G (packCoins m (hPk pk)).to_slice = _ at digest
  obtain ⟨a, pad, ha⟩ := pad64 m
  obtain ⟨s, back, hs, cp, put⟩ := suffix m (hPk pk) a ha
  have pub := publicHash h.h pk
  unfold encapsWith ind_cca.encapsulate constants.H_DIGEST_SIZE constants.SHARED_SECRET_SIZE
  rw [show lift (packSeed m).to_slice = Result.ok (packSeed m).to_slice by rfl, bind_ok,
    entropyG, bind_ok]
  simp only [lift, bind_ok, pad, hs, types.MlKemPublicKey.as_slice]
  change (withG g K).H
    (api.packEk pk).value.to_slice = _ at pub
  simp only [uncurry_apply_pair]
  rw [pub]
  simp only [cp, put, digest, bind_ok, splitDigest]
  have clear {n : Usize} (a : Equivalence.Statements.Buffer n) := spec_imp_exists (wipe a)
  obtain ⟨_, hm, _⟩ := clear (packSeed m)
  obtain ⟨_, hc, _⟩ := clear (packCoins m (hPk pk))
  obtain ⟨_, hd, _⟩ := clear (pack reply
    (size := 64#usize) (by scalar_tac))
  generalize split64 reply = kr
  obtain ⟨key, coins⟩ := kr
  have enc := Encryption.fromCore (Cipher.encrypt Layout.writers) h pk m coins
  simp only [uncurry_apply_pair]
  rw [encrypt_unchanged g, enc]
  cases Models.Functional.KPKE.encrypt pk m coins with
  | none => rw [rustResult, bind_div, bind_tc_div]; rfl
  | some ct =>
    have hk : variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.kdf
        (withG g K) (packSeed key).to_slice ((portable p).packCt ct).value = _ :=
      kdf K key ((portable p).packCt ct).value
    simp only [rustResult, hk, hm, hc, hd, bind_ok, bind_tc_ok,
      types.MlKemCiphertext.Insts.CoreConvertFromArrayU8SIZE.from]
    rfl

end MLKEM.Security.Libcrux
