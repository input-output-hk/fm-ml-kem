import MLKEM.Models.Functional.MLKEM
import MLKEM.Equivalence.Statements.Hashes

/-! Interpretation of the pure result in Aeneas. The refinement requires
success on every terminating input and rules out Rust errors in both cases. -/

namespace MLKEM.Equivalence.Libcrux
open Models.Gaudi Equivalence.Statements
open Aeneas.Std (Result)

def rustResult {α β : Type} (encode : α → β) : Option α → Result β
  | none => .div
  | some value => .ok (encode value)

/-- The three deterministic operations on structured FIPS 203 inputs.
Both validators are proved separately. -/
structure RustToPure [p : Params] [Keccak] : Prop where
  keygen : HashAgreement → ∀ d z : Seed,
    (portable p).keygen (packCoins d z) =
      rustResult (portable p).packPair (FIPS203.keygen d z)
  encapsulate : HashAgreement → ∀ (pk : PublicKey) (m : Seed),
    (portable p).encaps ((portable p).packEk pk) (packSeed m) =
      rustResult (fun out => ((portable p).packCt out.1, packSeed out.2)) (FIPS203.encapsulate pk m)
  decapsulate : HashAgreement → ∀ (sk : SecretKey) (ct : Ciphertext),
    (portable p).decaps ((portable p).packDk sk) ((portable p).packCt ct) =
      rustResult packSeed (FIPS203.decapsulate sk ct)

end MLKEM.Equivalence.Libcrux
