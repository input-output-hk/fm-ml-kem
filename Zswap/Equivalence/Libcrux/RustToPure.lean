import Zswap.Models.Functional.MLKEM
import Zswap.Equivalence.Statements.Hashes

/-! Interpretation of the pure result in Aeneas. The refinement requires
success on every terminating input and rules out Rust errors in both cases. -/

namespace Zswap.Equivalence.Libcrux
open Models.Gaudi Equivalence.Statements
open Aeneas.Std (Result)

def rustResult {α β : Type} (encode : α → β) : Option α → Result β
  | none => .div
  | some value => .ok (encode value)

/-- Remaining Rust targets. Both validators are proved separately. -/
structure RustToPure [p : Params] [Keccak] : Prop where
  keygen : HashAgreement → ∀ d z : Seed,
    (portable p).keygen (packCoins d z) =
      rustResult (portable p).packPair (Models.Functional.keygen d z)
  encapsulate : HashAgreement → ∀ (pk : PublicKey) (m : Seed),
    (portable p).encaps ((portable p).packEk pk) (packSeed m) =
      rustResult (fun out => ((portable p).packCt out.1, packSeed out.2)) (Models.Functional.encapsulate pk m)
  decapsulate : HashAgreement → ∀ (sk : SecretKey) (ct : Ciphertext),
    (portable p).decaps ((portable p).packDk sk) ((portable p).packCt ct) =
      rustResult packSeed (Models.Functional.decapsulate sk ct)

end Zswap.Equivalence.Libcrux
