import MLKEM.Equivalence.Libcrux.Codecs.Ciphertext.WriteCipher

/-! Compose the two refinements through the pure specification for all
five operations and all three parameter sets. The hash hypotheses are
part of the original targets in MLKEM.Equivalence.Statements. -/

namespace MLKEM.Equivalence
open Models.Gaudi Statements Libcrux

theorem rustToPure [Params] [Keccak] : RustToPure := by
  have enc := Encryption.fromCore (Cipher.encrypt Layout.writers)
  exact ⟨Product.rustKeygen, Encryption.wrapper enc, Decapsulation.wrapper Layout.decrypt enc⟩

theorem forParameters [Params] [Keccak] : ForParameters := compose rustToPure

theorem encapsulate [Params] [Keccak] : Encapsulate := forParameters.2.2.2.1

theorem decapsulate [Params] [Keccak] : Decapsulate := forParameters.2.2.2.2

/-- All fifteen public entry points agree, including implicit rejection
and the possibility of divergence in matrix expansion. -/
theorem allVariants : AllVariants := composeAll (fun {_ _} => rustToPure)

end MLKEM.Equivalence
