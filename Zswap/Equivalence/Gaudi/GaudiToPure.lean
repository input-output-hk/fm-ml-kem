import Zswap.Models.Functional.MLKEM
import Zswap.Models.Gaudi.MLKEM

/-! Interpretation of the pure result in Gaudi, independent of the Rust model. -/

namespace Zswap.Equivalence
open Models.Gaudi GaudisCrypt

noncomputable def gaudiResult {α : Type} : Option α → ProgramDenotation VariableAssignment α
  | none => ⊥
  | some value => pure value

/-- Only the three procedures require simulation. The validators already
use the same pure functions on both sides. -/
structure GaudiToPure [Params] [Keccak] : Prop where
  keygen : ∀ d z : Seed,
    procedureDenotation (Module.Proc.procedure MLKEM.keygen_internal) (d, z) =
      gaudiResult (Models.Functional.keygen d z)
  encapsulate : ∀ (pk : PublicKey) (m : Seed),
    procedureDenotation (Module.Proc.procedure MLKEM.encaps_internal) (pk, m) =
      gaudiResult (Models.Functional.encapsulate pk m)
  decapsulate : ∀ (sk : SecretKey) (ct : Ciphertext),
    procedureDenotation (Module.Proc.procedure MLKEM.decaps_internal) (ct, sk) =
      gaudiResult (Models.Functional.decapsulate sk ct)

end Zswap.Equivalence
