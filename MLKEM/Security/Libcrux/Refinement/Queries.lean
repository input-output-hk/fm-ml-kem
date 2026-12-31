import MLKEM.Security.Specification.Experiments.Games
import MLKEM.Security.Libcrux.Refinement.Encapsulation
import MLKEM.Security.Libcrux.Refinement.Decapsulation

/-! Recover the oracle input from the wire-format keys and ciphertext.
The replay handler accepts only the 64 bytes sent to the game oracle.
The reply lemmas prove that the mismatch branch is unreachable. -/

namespace MLKEM.Security.Libcrux
open Specification
open Models.Gaudi Equivalence.Statements Models.Libcrux MLKEM.Equivalence MLKEM.Equivalence.Libcrux Aeneas Aeneas.Std WP
open Equivalence.Libcrux.Portable Equivalence.Libcrux.KeyGeneration Equivalence.Libcrux.Decapsulation
open Equivalence.Libcrux.Matrix (K)
open Equivalence.Libcrux.Encryption (sizes)
variable [p : Params]

open scoped Classical
noncomputable section

def unpackSeed := (Equiv.ofBijective packSeed seedBijective).symm
def unpackPair := (Equiv.ofBijective (portable p).packPair (pairBijective _)).symm
def unpackCt := (Equiv.ofBijective (portable p).packCt (ctBijective _)).symm

def readSeed (s : Equivalence.Statements.ByteSlice) : Seed :=
  Vector.ofFn fun i => (readBytes s)[i.val]?.getD 0

omit p in
theorem read_pack (s : Seed) : readSeed (packSeed s).to_slice = s := by
  have hr : readBytes (packSeed s).to_slice = s.toList := by
    simp only [readBytes, Array.val_to_slice, packSeed, pack, Array.from_val]
    rw [List.map_map]
    exact List.map_id _
  apply Vector.ext
  intro i hi
  simp [readSeed, hr]

def encInput (pk : PublicKey) (m : Seed) : Result Query := do
  let dig ← (hasher K).H ((portable p).packEk pk).value.to_slice
  .ok (unpackSeed (packSeed m), unpackSeed dig)

def decInput (sk : SecretKey) (ct : Ciphertext) : Result Query := do
  let parts ← types.unpack_private_key (config p).privateSize (portable p).ekSize
    ((portable p).packDk sk).value.to_slice
  let m ← ind_cpa.decrypt K sizes.c1 sizes.u sizes.v ops parts.1 ((portable p).packCt ct).value
  .ok (unpackSeed m, readSeed parts.2.2.1)

def answer (query : Query) (kr : Reply) : DigestFn := fun bytes =>
  if bytes = (packCoins query.1 query.2).to_slice
  then .ok (packCoins kr.1 kr.2)
  else .div

omit p in
theorem answer_at (query : Query) (kr : Reply) :
    answer query kr (packCoins query.1 query.2).to_slice =
      .ok (pack (kr.1 ++ kr.2) (by scalar_tac)) := by
  rw [answer, if_pos rfl]; rfl

omit p in
@[simp] theorem unpack_seed (s : Seed) : unpackSeed (packSeed s) = s :=
  (Equiv.ofBijective packSeed seedBijective).symm_apply_apply _

variable [Keccak]

theorem enc_input (h : HashAgreement) (pk : PublicKey) (m : Seed) :
    encInput pk m = .ok (source.encQuery pk m) := by
  rw [encInput, Encryption.publicHash h.h, bind_ok]
  simp only [unpack_seed]; rfl

theorem dec_input (sk : SecretKey) (ct : Ciphertext) :
    decInput sk ct = .ok (source.decQuery sk ct) := by
  obtain ⟨s, pk, dig, z⟩ := sk
  rw [decInput, fields, bind_ok]
  dsimp only
  rw [Layout.decrypt, bind_ok]
  simp only [unpack_seed, read_pack]; rfl

end
end MLKEM.Security.Libcrux
