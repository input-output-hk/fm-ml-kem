import FIPS203.Serialization

/-! FIPS 203 Algorithms 7 and 8. Extract the two candidates from each
triple of bytes and sample the centered binomial distribution. -/

namespace FIPS203

def samplePolyCBD (eta : Nat) (bytes : Bytes (64 * eta)) : Poly :=
  let bit := fun (i : Nat) => (bytes.getD (i / 8) 0).toNat / 2^(i % 8) % 2
  let count := fun (start : Nat) => ((List.range eta).map fun j => bit (start + j)).sum
  Vector.ofFn fun i =>
    let start := 2 * i.val * eta
    (count start : Coeff) - (count (start + eta) : Coeff)

def candidates (block : Bytes 168) (k : Nat) : Nat × Nat :=
  let a := (block.getD k 0).toNat
  let b := (block.getD (k+1) 0).toNat
  let c := (block.getD (k+2) 0).toNat
  (a + 256 * (b % 16), b / 16 + 16 * c)

def noise [Keccak] (eta : Nat) (seed : Seed) (nonce : Nat) :=
  samplePolyCBD eta (prf eta seed nonce)

def initXof [Keccak] (rho : Seed) (i j : Nat) :=
  Keccak.shake128Absorb (rho.toList ++ [i.toUInt8, j.toUInt8])

variable [Params] [Keccak]

def noiseVec (eta : Nat) (seed : Seed) (start : Nat) : PolyVec :=
  Vector.ofFn fun i => noise eta seed (start + i.val)

end FIPS203
