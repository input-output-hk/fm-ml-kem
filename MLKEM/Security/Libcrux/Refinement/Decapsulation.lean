import MLKEM.Security.Libcrux.Refinement.RustHash

/-! The extracted decapsulation calls G on the decrypted message
and stored hash, then performs the real re-encryption and selection. -/

namespace MLKEM.Security.Libcrux
open Models.Gaudi Equivalence.Statements Models.Libcrux MLKEM.Equivalence MLKEM.Equivalence.Libcrux Aeneas Aeneas.Std WP
open Equivalence.Libcrux.Portable Equivalence.Libcrux.KeyGeneration Equivalence.Libcrux.Decapsulation
open Equivalence.Libcrux.Matrix (K)
open Equivalence.Libcrux.Encryption (sizes)
variable [p : Params]

variable [Keccak]

theorem decaps_reply (h : HashAgreement) (sk : SecretKey) (ct : Ciphertext)
    (g : DigestFn) (reply : Bytes 64)
    (digest : g (packCoins (Models.Functional.KPKE.decrypt sk.1 ct) sk.2.2.1).to_slice =
      .ok (pack reply (by scalar_tac))) :
    decapsWith g ((portable p).packDk sk) ((portable p).packCt ct) =
      rustResult packSeed
        (do let expected ← Models.Functional.KPKE.encrypt sk.2.1 (Models.Functional.KPKE.decrypt sk.1 ct) (split64 reply).2
            pure (if expected != ct then rejectKey sk.2.2.2 ct else (split64 reply).1)) := by
  change (withG g K).G (packCoins (Models.Functional.KPKE.decrypt sk.1 ct) sk.2.2.1).to_slice = _ at digest
  obtain ⟨s, pk, dig, z⟩ := sk
  have decrypted := Layout.decrypt s ct
  dsimp only at digest ⊢
  generalize he : Models.Functional.KPKE.decrypt s ct = m at decrypted digest ⊢
  obtain ⟨a, pad, ha⟩ := Encryption.pad64 m
  obtain ⟨u, put, part, cp, full⟩ := Encryption.suffix m dig a ha
  have clear {n : Usize} (a : Equivalence.Statements.Buffer n) := spec_imp_exists (wipe a)
  obtain ⟨_, hw, _⟩ := clear (packCoins m dig)
  obtain ⟨a', v, back, init, suf, copy, buf⟩ := build z ct
  unfold decapsWith ind_cca.decapsulate constants.SHARED_SECRET_SIZE
  simp only [lift, bind_ok]
  rw [fields, bind_ok]
  simp only [uncurry_apply_pair]
  rw [decrypted]
  simp only [pad, part, bind_ok]
  simp only [uncurry_apply_pair]
  rw [cp]
  simp only [full, digest, hw, splitDigest, bind_ok]
  obtain ⟨_, hd, _⟩ := clear (pack reply
    (size := 64#usize) (by scalar_tac))
  generalize split64 reply = kr
  obtain ⟨key, coins⟩ := kr
  have asRef : types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref ((portable p).packCt ct) =
      Result.ok ((portable p).packCt ct).value.to_slice := rfl
  simp only [uncurry_apply_pair]
  rw [init]
  simp only [suf, bind_ok, asRef]
  simp only [uncurry_apply_pair]
  rw [copy]
  have rej := reject h z ct
  change (withG g K).PRF
    32#usize (material z ct).to_slice = _ at rej
  simp only [buf, rej, bind_ok]
  have reenc := Encryption.fromCore (Cipher.encrypt Layout.writers) h pk m coins
  rw [encrypt_unchanged g, reenc]
  cases Models.Functional.KPKE.encrypt pk m coins with
  | none => simp only [rustResult, bind_div]; rfl
  | some expected =>
    have pass (seed : Seed) : variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.kdf
        (withG g K) (packSeed seed).to_slice ((portable p).packCt ct).value = .ok (packSeed seed) :=
      Encryption.kdf K seed ((portable p).packCt ct).value
    obtain ⟨_, hm, _⟩ := clear (packSeed m)
    obtain ⟨_, hz, _⟩ := clear (material z ct)
    obtain ⟨_, hr, _⟩ := clear (packSeed (rejectKey z ct))
    obtain ⟨_, hc, _⟩ := clear ((portable p).packCt expected).value
    obtain ⟨_, hk, _⟩ := clear (packSeed key)
    simp only [rustResult, types.MlKemCiphertext.as_slice, bind_ok, pass,
      chooseSecret, hm, hd, hz, hr, hc, hk]
    rfl

end MLKEM.Security.Libcrux
