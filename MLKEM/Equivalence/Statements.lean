import MLKEM.Models.Gaudi.MLKEM
import MLKEM.Equivalence.Statements.Hashes

/-! Functional equivalence targets for the deterministic, packed ML-KEM API.
Equivalence.Complete covers the parametric targets. Equivalence.Concrete supplies
the hash proofs for the executable FIPS 202 instance. -/

namespace MLKEM.Equivalence.Statements
open GaudisCrypt Models.Gaudi
open Aeneas.Std (Result)

/-- On success, the procedure returns a single matching value with probability
one from every initial memory, preserving the globals. Rust divergence must
match zero termination mass. A Rust error can never satisfy the relation. -/
def Agrees {α β : Type} (encode : α → β) (rust : Result β)
    (gaudi : ProgramDenotation VariableAssignment α) : Prop :=
  match rust.match with
  | .ok value => ∃ out, value = encode out ∧ gaudi = pure out
  | .vis (.fail _) _ => False
  | .div => gaudi = ⊥

variable [p : Params]

/-- Every public-key encoding, including out-of-range coefficients. -/
def ValidatePublicKey : Prop :=
  let api := portable p
  ∀ pk : PublicKey, api.checkEk (api.packEk pk) = .ok (checkEk pk)

variable [Keccak]

/-- The extra typed ciphertext argument to the Rust check is arbitrary. -/
def ValidatePrivateKey : Prop :=
  Hash256Agreement →
  let api := portable p
  ∀ (sk : SecretKey) (ct : Ciphertext),
    api.checkDk (api.packDk sk) (api.packCt ct) = .ok (checkDk sk)

/-- Both serialized keys must match for the same two input seeds. -/
def Keygen : Prop :=
  HashAgreement →
  let api := portable p
  ∀ d z : Seed,
    Agrees api.packPair (api.keygen (packCoins d z))
      (procedureDenotation (Module.Proc.procedure MLKEM.keygen_internal) (d, z))

/-- The raw encapsulation operation consumes its input bytes directly.
Compare the complete ciphertext and shared secret for the same coins. -/
def Encapsulate : Prop :=
  HashAgreement →
  let api := portable p
  ∀ (pk : PublicKey) (m : Seed),
    Agrees (fun out : Ciphertext × Seed => (api.packCt out.1, packSeed out.2))
      (api.encaps (api.packEk pk) (packSeed m))
      (procedureDenotation (Module.Proc.procedure MLKEM.encaps_internal) (pk, m))

/-- Quantifying over all ciphertexts includes implicit rejection. The stored
public-key hash and rejection seed are taken verbatim from the input key. -/
def Decapsulate : Prop :=
  HashAgreement →
  let api := portable p
  ∀ (sk : SecretKey) (ct : Ciphertext),
    Agrees packSeed (api.decaps (api.packDk sk) (api.packCt ct))
      (procedureDenotation (Module.Proc.procedure MLKEM.decaps_internal) (ct, sk))

def ForParameters : Prop :=
  ValidatePublicKey ∧ ValidatePrivateKey ∧ Keygen ∧ Encapsulate ∧ Decapsulate

def AllVariants : Prop :=
  ∀ hashes : Keccak,
    @ForParameters params512 hashes ∧ @ForParameters params768 hashes ∧
    @ForParameters params1024 hashes

end MLKEM.Equivalence.Statements
