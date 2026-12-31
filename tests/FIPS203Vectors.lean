import FIPS203.Bytes
import MLKEM.Models.Gaudi.Keccak

/-! Execute the pure interface on the ACVP cases supplied by fips203_vectors.py.
Each input line contains an operation, parameter set, test ID and hex fields. -/

open FIPS203
attribute [local instance] MLKEM.Models.Gaudi.FIPS202.keccak

private def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def bytes {n : Nat} (s : String) : Option (Bytes n) := do
  let hex := s.toUTF8
  guard (hex.size == 2 * n)
  Vector.ofFnM fun i => do
    let hi ← hexVal (Char.ofNat hex[2 * i.val]!.toNat)
    let lo ← hexVal (Char.ofNat hex[2 * i.val + 1]!.toNat)
    return UInt8.ofNat (16 * hi + lo)

private def flag : String → Option Bool
  | "1" => some true
  | "0" => some false
  | _ => none

private def checkCase (p : Params) (op : String) (fields : List String) : Option Bool := do
  let _ : Params := p
  match op, fields with
  | "keygen", [d, z, ek, dk] =>
    let keys ← keyGenInternal (← bytes d) (← bytes z)
    return keys == (← bytes ek, ← bytes dk)
  | "encaps", [ek, m, k, c] =>
    let result ← encapsInternal (← bytes ek) (← bytes m)
    return result == (← bytes k, ← bytes c)
  | "decap_gen", [d, z, c, k] =>
    let (_, dk) ← keyGenInternal (← bytes d) (← bytes z)
    let actual ← decapsInternal dk (← bytes c)
    return actual == (← bytes k)
  | "decap", [dk, c, k] =>
    let actual ← decapsInternal (← bytes dk) (← bytes c)
    return actual == (← bytes k)
  | "ekCheck", [ek, expected] => return checkEncapsulationKey (← bytes ek) == (← flag expected)
  | "dkCheck", [dk, expected] => return checkDecapsulationKey (← bytes dk) == (← flag expected)
  | _, _ => none

def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut count := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let op :: param :: id :: fields := line.trimAscii.toString.splitOn " "
      | throw <| IO.userError "Malformed case"
    let p ← match param with
      | "512" => pure params512
      | "768" => pure params768
      | "1024" => pure params1024
      | _ => throw <| IO.userError s!"Unknown parameter set {param}"
    match checkCase p op fields with
    | some true => count := count + 1
    | some false => throw <| IO.userError s!"{op} ML-KEM-{param} tcId {id} mismatch"
    | none => throw <| IO.userError s!"{op} ML-KEM-{param} tcId {id} invalid fields or no result"
  if count == 0 then throw <| IO.userError "Empty vector set"
  IO.println count
