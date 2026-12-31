import MLKEM.Models.Gaudi.Serialization
import MLKEM.Models.Libcrux.Portable

/-! The wire format shared by the Formosa and Aeneas definitions.
Lengths are checked when the three portable APIs are bound. -/

namespace MLKEM.Equivalence.Statements
open Models.Gaudi Models.Libcrux.types
open Aeneas.Std (Usize U8 Result)

abbrev Buffer (n : Usize) := Aeneas.Std.Array U8 n

def byte (b : UInt8) : U8 := ⟨b.toBitVec⟩

def pack {n : Nat} (xs : Bytes n) {size : Usize} (h : n = size.val) : Buffer size :=
  Aeneas.Std.Array.from (xs.toList.map byte) (by simpa using h)

def packSeed (seed : Seed) : Buffer 32#usize := pack seed (by scalar_tac)
def packCoins (d z : Seed) : Buffer 64#usize := pack (d ++ z) (by scalar_tac)

/-- A binding to all five extracted functions with the widths of a single parameter set. -/
structure Portable (p : Params) where
  ekSize : Usize
  dkSize : Usize
  ctSize : Usize
  ekLength : 384 * @kvec p + 32 = ekSize.val
  dkLength : 384 * @kvec p + (384 * @kvec p + 32) + 32 + 32 = dkSize.val
  ctLength : 32 * @du p * @kvec p + 32 * @dv p = ctSize.val
  keygen : Buffer 64#usize → Result (MlKemKeyPair dkSize ekSize)
  encaps : MlKemPublicKey ekSize → Buffer 32#usize →
    Result (MlKemCiphertext ctSize × Buffer 32#usize)
  decaps : MlKemPrivateKey dkSize → MlKemCiphertext ctSize → Result (Buffer 32#usize)
  checkEk : MlKemPublicKey ekSize → Result Bool
  checkDk : MlKemPrivateKey dkSize → MlKemCiphertext ctSize → Result Bool

noncomputable def portable : (p : Params) → Portable p
  | ⟨.mlkem512⟩ => {
      ekSize := 800#usize
      dkSize := 1632#usize
      ctSize := 768#usize
      ekLength := by change 800 = _; scalar_tac
      dkLength := by change 1632 = _; scalar_tac
      ctLength := by change 768 = _; scalar_tac
      keygen := Models.Libcrux.mlkem512.portable.generate_key_pair
      encaps := Models.Libcrux.mlkem512.portable.encapsulate
      decaps := Models.Libcrux.mlkem512.portable.decapsulate
      checkEk := Models.Libcrux.mlkem512.portable.validate_public_key
      checkDk := Models.Libcrux.mlkem512.portable.validate_private_key
    }
  | ⟨.mlkem768⟩ => {
      ekSize := 1184#usize
      dkSize := 2400#usize
      ctSize := 1088#usize
      ekLength := by change 1184 = _; scalar_tac
      dkLength := by change 2400 = _; scalar_tac
      ctLength := by change 1088 = _; scalar_tac
      keygen := Models.Libcrux.mlkem768.portable.generate_key_pair
      encaps := Models.Libcrux.mlkem768.portable.encapsulate
      decaps := Models.Libcrux.mlkem768.portable.decapsulate
      checkEk := Models.Libcrux.mlkem768.portable.validate_public_key
      checkDk := Models.Libcrux.mlkem768.portable.validate_private_key
    }
  | ⟨.mlkem1024⟩ => {
      ekSize := 1568#usize
      dkSize := 3168#usize
      ctSize := 1568#usize
      ekLength := by change 1568 = _; scalar_tac
      dkLength := by change 3168 = _; scalar_tac
      ctLength := by change 1568 = _; scalar_tac
      keygen := Models.Libcrux.mlkem1024.portable.generate_key_pair
      encaps := Models.Libcrux.mlkem1024.portable.encapsulate
      decaps := Models.Libcrux.mlkem1024.portable.decapsulate
      checkEk := Models.Libcrux.mlkem1024.portable.validate_public_key
      checkDk := Models.Libcrux.mlkem1024.portable.validate_private_key
    }

variable [p : Params]

def publicBytes (pk : PublicKey) := pk.1 ++ pk.2

def Portable.packEk (api : Portable p) (pk : PublicKey) : MlKemPublicKey api.ekSize :=
  ⟨pack (publicBytes pk) api.ekLength⟩

def Portable.packDk (api : Portable p) (sk : SecretKey) : MlKemPrivateKey api.dkSize :=
  let (s, pk, hpk, z) := sk
  ⟨pack (s ++ publicBytes pk ++ hpk ++ z) api.dkLength⟩

def Portable.packCt (api : Portable p) (ct : Ciphertext) : MlKemCiphertext api.ctSize :=
  ⟨pack (ct.1 ++ ct.2) api.ctLength⟩

def Portable.packPair (api : Portable p) (keys : PublicKey × SecretKey) :
    MlKemKeyPair api.dkSize api.ekSize :=
  { pk := api.packEk keys.1, sk := api.packDk keys.2 }

end MLKEM.Equivalence.Statements

/-- Recover both the postcondition and the equality needed to rewrite a Rust call.
Aeneas's `WP.spec_exists` returns only the postcondition. -/
theorem MLKEM.spec_imp_exists {α : Type} {m : Aeneas.Std.Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec m P) : ∃ y, m = .ok y ∧ P y := by
  cases m with
  | ret y => exact ⟨y, rfl, (Aeneas.Std.WP.spec_ok y).mp h⟩
  | vis i k => exact ((Aeneas.Std.WP.spec_vis i k).mp h).elim
  | div => exact (Aeneas.Std.WP.spec_div.mp h).elim
