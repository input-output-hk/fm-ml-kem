import Zswap.Equivalence.Statements
import Zswap.Equivalence.Gaudi.GaudiKEM
import Zswap.Equivalence.Libcrux.KeyGen.KeyGeneration
import Zswap.Equivalence.Libcrux.KEM.PrivateKey
import Zswap.Equivalence.Libcrux.KEM.PublicKey

/-! Gaudi refinement is proved. Rust refinement suffices for the original
targets, including the failure and divergence clauses. -/

namespace Zswap.Equivalence
open Models.Gaudi Statements Libcrux GaudisCrypt
open Aeneas.Std (Result)

theorem agreeViaPure {α β : Type} {encode : α → β} {rust : Result β}
    {gaudi : ProgramDenotation VariableAssignment α} {out : Option α}
    (hr : rust = rustResult encode out) (hg : gaudi = gaudiResult out) :
    Agrees encode rust gaudi := by
  rw [hr, hg]
  cases out with
  | none => rfl
  | some value => exact ⟨value, rfl, rfl⟩

/-- This reduction can be used without proving either ciphertext operation. -/
theorem keygenFromPKE [Params] [Keccak] (h : KeyGeneration.PkeKeygen) : Keygen := by
  intro hashes api d z
  exact agreeViaPure (KeyGeneration.wrapper h hashes d z) (gaudiToPure.keygen d z)

theorem compose [Params] [Keccak] (r : RustToPure) : ForParameters := by
  refine ⟨validatePublicKey, validatePrivateKey, ?_, ?_, ?_⟩
  · intro hashes api d z
    exact agreeViaPure (r.keygen hashes d z) (gaudiToPure.keygen d z)
  · intro hashes api pk m
    exact agreeViaPure (r.encapsulate hashes pk m) (gaudiToPure.encapsulate pk m)
  · intro hashes api sk ct
    exact agreeViaPure (r.decapsulate hashes sk ct) (gaudiToPure.decapsulate sk ct)

theorem composeAll (r : ∀ [Params] [Keccak], RustToPure) : AllVariants := by
  intro hashes
  have atParams (p : Params) : @ForParameters p hashes :=
    @compose p hashes (@r p hashes)
  exact ⟨atParams params512, atParams params768, atParams params1024⟩

end Zswap.Equivalence
