import FIPS203
import MLKEM.Equivalence.Libcrux.RustToPure
import MLKEM.Equivalence.Libcrux.KEM.PublicKey
import MLKEM.Equivalence.Libcrux.KEM.PrivateKey

/-! Byte-for-byte refinement of the deterministic FIPS 203 interface by
the five extracted portable libcrux operations. Every fixed-length input is
covered, including keys that do not pass the separate validation functions. -/

namespace MLKEM.Equivalence
open FIPS203 Statements Libcrux

variable [p : Params] [Keccak]

structure RustFIPS203 : Prop where
  checkEk : ∀ ek : EncapsulationKey,
    (portable p).checkEk ⟨pack ek (portable p).ekLength⟩ = .ok (checkEncapsulationKey ek)
  checkDk : ∀ (dk : DecapsulationKey) (c : EncodedCiphertext),
    (portable p).checkDk ⟨pack dk (portable p).dkLength⟩ ⟨pack c (portable p).ctLength⟩ =
      .ok (checkDecapsulationKey dk)
  keygen : ∀ d z : Seed,
    (portable p).keygen (packCoins d z) =
      rustResult (fun out => { pk := ⟨pack out.1 (portable p).ekLength⟩,
                               sk := ⟨pack out.2 (portable p).dkLength⟩ }) (keyGenInternal d z)
  encapsulate : ∀ (ek : EncapsulationKey) (m : Seed),
    (portable p).encaps ⟨pack ek (portable p).ekLength⟩ (packSeed m) =
      rustResult (fun out => (⟨pack out.2 (portable p).ctLength⟩, packSeed out.1))
        (encapsInternal ek m)
  decapsulate : ∀ (dk : DecapsulationKey) (c : EncodedCiphertext),
    (portable p).decaps ⟨pack dk (portable p).dkLength⟩ ⟨pack c (portable p).ctLength⟩ =
      rustResult packSeed (decapsInternal dk c)

/-- Lift the structured proof through the lossless byte encodings, swapping
the two encapsulation outputs to match libcrux's calling convention. -/
theorem Libcrux.RustToPure.toFIPS203 (r : RustToPure) (h : HashAgreement) : RustFIPS203 := by
  constructor
  · intro ek
    rw [← encodeEk_decodeEk ek, checkEncapsulationKey, decodeEk_encodeEk]
    exact Libcrux.validatePublicKey _
  · intro dk c
    rw [← encodeDk_decodeDk dk, ← encodeCt_decodeCt c, checkDecapsulationKey, decodeDk_encodeDk]
    exact Libcrux.validatePrivateKey h.h _ _
  · intro d z
    rw [r.keygen h, keyGenInternal]
    cases FIPS203.keygen d z <;> rfl
  · intro ek m
    rw [← encodeEk_decodeEk ek, encapsInternal, decodeEk_encodeEk]
    refine (r.encapsulate h (decodeEk ek) m).trans ?_
    cases FIPS203.encapsulate (decodeEk ek) m <;> rfl
  · intro dk c
    rw [← encodeDk_decodeDk dk, ← encodeCt_decodeCt c, decapsInternal,
      decodeDk_encodeDk, decodeCt_encodeCt]
    exact r.decapsulate h _ _

end MLKEM.Equivalence
