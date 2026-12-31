import MLKEM.Equivalence.Complete
import MLKEM.Equivalence.Libcrux.FIPS203
import MLKEM.Equivalence.Libcrux.Keccak.KeccakSponge

/-! Specialize all five equivalence targets to the executable FIPS 202 instance. -/

namespace MLKEM.Equivalence
open Models.Gaudi Statements Libcrux GaudisCrypt
attribute [local instance] FIPS202.keccak

/-- The extracted operations agree with the FIPS 203 byte interface for
all three parameter sets, with the concrete SHA-3 and SHAKE proofs. -/
theorem rustFIPS203 [Params] : RustFIPS203 :=
  rustToPure.toFIPS203 Libcrux.SHA3.hashAgreement

/-- All three parameter sets share the same proof, with the hash
correspondences supplied by the portable SHA-3 extraction. -/
theorem concreteAgreement [p : Params] :
    let api := portable p
    (∀ pk : PublicKey, api.checkEk (api.packEk pk) = .ok (checkEk pk)) ∧
    (∀ (sk : SecretKey) (ct : Ciphertext),
      api.checkDk (api.packDk sk) (api.packCt ct) = .ok (checkDk sk)) ∧
    (∀ d z : Seed,
      Agrees api.packPair (api.keygen (packCoins d z))
        (procedureDenotation (Module.Proc.procedure MLKEM.keygen_internal) (d, z))) ∧
    (∀ (pk : PublicKey) (m : Seed),
      Agrees (fun out : Ciphertext × Seed => (api.packCt out.1, packSeed out.2))
        (api.encaps (api.packEk pk) (packSeed m))
        (procedureDenotation (Module.Proc.procedure MLKEM.encaps_internal) (pk, m))) ∧
    (∀ (sk : SecretKey) (ct : Ciphertext),
      Agrees packSeed (api.decaps (api.packDk sk) (api.packCt ct))
        (procedureDenotation (Module.Proc.procedure MLKEM.decaps_internal) (ct, sk))) := by
  obtain ⟨pub, priv, kg, enc, dec⟩ := forParameters
  have h := Libcrux.SHA3.hashAgreement
  exact ⟨pub, priv h.h, kg h, enc h, dec h⟩

end MLKEM.Equivalence
