import MLKEM.Equivalence.Libcrux.KEM.Rejection

/-! The portable decapsulation wrapper reduces to K-PKE decryption
and the same encryption operation used by encapsulation. -/

namespace MLKEM.Equivalence.Libcrux.Decapsulation
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable KeyGeneration
open Matrix (K rankEq)
open Encryption (sizes)

variable [p : Params]

def DecryptSpec : Prop :=
  ∀ (s : PKVec) (ct : Ciphertext),
    ind_cpa.decrypt K sizes.c1 sizes.u sizes.v ops (pack s (config p).size).to_slice
      ((portable p).packCt ct).value = .ok (packSeed (Models.Functional.KPKE.decrypt s ct))

variable [Keccak]

theorem wrapper (dec : DecryptSpec) (enc : Encryption.EncryptSpec)
    (h : HashAgreement) (sk : SecretKey) (ct : Ciphertext) :
    (portable p).decaps ((portable p).packDk sk) ((portable p).packCt ct) =
      rustResult packSeed (Models.Functional.decapsulate sk ct) := by
  let api := portable p
  let cfg := config p
  have entry : api.decaps (api.packDk sk) (api.packCt ct) =
      ind_cca.decapsulate cfg.privateSize api.ekSize cfg.privateSize sizes.c1 sizes.c2
        sizes.u sizes.v sizes.block cfg.eta cfg.randomSize 2#usize 128#usize inputSize
        ops (hasher K) scheme (api.packDk sk) (api.packCt ct) := by
    rcases p with ⟨_ | _ | _⟩ <;> rfl
  obtain ⟨s, pk, dig, z⟩ := sk
  have decrypted := dec s ct
  unfold Models.Functional.decapsulate
  dsimp only
  generalize he : Models.Functional.KPKE.decrypt s ct = m at decrypted ⊢
  obtain ⟨a, pad, ha⟩ := Encryption.pad64 m
  obtain ⟨u, put, part, cp, full⟩ := Encryption.suffix m dig a ha
  have digest := Encryption.derive h K m dig
  change hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.G K
    (packCoins m dig).to_slice = _ at digest
  have clear {n : Usize} (a : Equivalence.Statements.Buffer n) := spec_imp_exists (wipe a)
  obtain ⟨_, hw, _⟩ := clear (packCoins m dig)
  obtain ⟨a', v, back, init, suf, copy, buf⟩ := build z ct
  rw [entry]
  unfold ind_cca.decapsulate constants.SHARED_SECRET_SIZE
  simp only [lift, bind_ok]
  rw [fields, bind_ok]
  simp only [uncurry_apply_pair]
  rw [decrypted]
  simp only [pad, part, bind_ok]
  simp only [uncurry_apply_pair]
  rw [cp]
  simp only [full, digest, hw, splitDigest, bind_ok]
  obtain ⟨_, hd, _⟩ := clear (pack (Keccak.sha3_512 (m.toList ++ dig.toList))
    (size := 64#usize) (by scalar_tac))
  unfold gMhpk
  generalize split64 (Keccak.sha3_512 (m.toList ++ dig.toList)) = kr
  obtain ⟨key, coins⟩ := kr
  have asRef : types.MlKemCiphertext.Insts.CoreConvertAsRefSliceU8.as_ref (api.packCt ct) =
      Result.ok ((portable p).packCt ct).value.to_slice := rfl
  simp only [uncurry_apply_pair]
  rw [init]
  simp only [suf, bind_ok, asRef]
  simp only [uncurry_apply_pair]
  rw [copy]
  have rej := reject h z ct
  change hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.PRF K
    32#usize (material z ct).to_slice = _ at rej
  simp only [buf, rej, bind_ok]
  have reenc := enc h pk m coins
  unfold Encryption.encrypt at reenc
  rw [reenc]
  cases Models.Functional.KPKE.encrypt pk m coins with
  | none => simp only [rustResult, bind_div]; rfl
  | some expected =>
    have pass (seed : Seed) : variant.MlKem.Insts.Libcrux_ml_kemVariantVariant.kdf
        (hasher K) (packSeed seed).to_slice (api.packCt ct).value = .ok (packSeed seed) :=
      Encryption.kdf K seed (api.packCt ct).value
    obtain ⟨_, hm, _⟩ := clear (packSeed m)
    obtain ⟨_, hz, _⟩ := clear (material z ct)
    obtain ⟨_, hr, _⟩ := clear (packSeed (rejectKey z ct))
    obtain ⟨_, hc, _⟩ := clear ((portable p).packCt expected).value
    obtain ⟨_, hk, _⟩ := clear (packSeed key)
    simp only [rustResult, types.MlKemCiphertext.as_slice, bind_ok, pass,
      chooseSecret, hm, hd, hz, hr, hc, hk]
    rfl

theorem decapsulate (dec : DecryptSpec) (enc : Encryption.CoreSpec) : Decapsulate := by
  intro h api sk ct
  exact agreeViaPure (wrapper dec (Encryption.fromCore enc) h sk ct)
    (gaudiToPure.decapsulate sk ct)

end MLKEM.Equivalence.Libcrux.Decapsulation
