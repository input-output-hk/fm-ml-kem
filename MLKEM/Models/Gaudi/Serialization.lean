import MLKEM.Models.Gaudi.Algebra

/-! Serialization.ec and Symmetric.ec. Bytes and coefficients are packed low bit
first. Typed vectors retain the EC array lengths. Keccak represents the imported
FIPS 202 operations, including the state carried between SHAKE128 blocks. -/

namespace MLKEM.Models.Gaudi

def byteEncode {n : Nat} (width : Nat) (xs : Vector Nat n) (size : Nat) : Bytes size :=
  Vector.ofFn fun i =>
    UInt8.ofNat (((List.range 8).map fun j =>
      let pos := 8*i.val + j
      let x := xs.getD (pos / width) 0
      (x / 2^(pos % width) % 2) * 2^j).sum)

def byteDecode {size : Nat} (width : Nat) (bytes : Bytes size) (n : Nat) : Vector Nat n :=
  Vector.ofFn fun i =>
    ((List.range width).map fun j =>
      let pos := width*i.val + j
      let x := (bytes.getD (pos / 8) 0).toNat
      (x / 2^(pos % 8) % 2) * 2^j).sum

abbrev Seed := Bytes 32
abbrev State := Vector UInt64 25

class Keccak where
  sha3_256 : List UInt8 → Seed
  sha3_512 : List UInt8 → Bytes 64
  shake256 : List UInt8 → (n : Nat) → Bytes n
  shake128Absorb : List UInt8 → State
  shake128Squeeze : State → State × Bytes 168

def split64 (x : Bytes 64) : Seed × Seed :=
  (Vector.ofFn fun i => x.getD i.val 0, Vector.ofFn fun i => x.getD (32+i.val) 0)

def encode1 (m : Poly) : Seed := byteEncode 1 (m.map (compress 1)) 32
def decode1 (m : Seed) : Poly := (byteDecode 1 m 256).map (decompress 1)

variable [Params]

abbrev PKVec := Bytes (384 * kvec)
abbrev PublicKey := PKVec × Seed
abbrev SecretKey := PKVec × PublicKey × Seed × Seed
abbrev CtVec := Bytes (32 * du * kvec)
abbrev CtPoly := Bytes (32 * dv)
abbrev Ciphertext := CtVec × CtPoly

def encodeVec (width : Nat) (f : Coeff → Nat) (v : PolyVec) : Bytes (32 * width * kvec) :=
  let xs : Vector Nat (256 * kvec) := Vector.ofFn fun i =>
    f ((v.getD (i.val / 256) zeroPoly).getD (i.val % 256) 0)
  byteEncode width xs (32 * width * kvec)

def decodeVec (width : Nat) (f : Nat → Coeff) (b : Bytes (32 * width * kvec)) : PolyVec :=
  let xs := byteDecode width b (256 * kvec)
  Vector.ofFn fun i => Vector.ofFn fun j => f (xs.getD (256*i.val + j.val) 0)

def encode12Vec : PolyVec → PKVec := encodeVec 12 ZMod.val
def decode12Vec : PKVec → PolyVec := decodeVec 12 Nat.cast
def encodeU : PolyVec → CtVec := encodeVec du (compress du)
def decodeU : CtVec → PolyVec := decodeVec du (decompress du)
def encodeV (v : Poly) : CtPoly := byteEncode dv (v.map (compress dv)) (32 * dv)
def decodeV (v : CtPoly) : Poly := (byteDecode dv v 256).map (decompress dv)

def checkEk (pk : PublicKey) : Bool := encode12Vec (decode12Vec pk.1) == pk.1
def ctZero : Ciphertext := (Vector.replicate _ 0, Vector.replicate _ 0)
def ssZero : Seed := Vector.replicate 32 0

variable [Keccak]

def gCoinsDS (coins : Seed) := split64 (Keccak.sha3_512 (coins.toList ++ [kvec.toUInt8]))
def gMhpk (m hpk : Seed) := split64 (Keccak.sha3_512 (m.toList ++ hpk.toList))
def hPk (pk : PublicKey) := Keccak.sha3_256 (pk.1.toList ++ pk.2.toList)
def rejectKey (z : Seed) (c : Ciphertext) :=
  Keccak.shake256 (z.toList ++ c.1.toList ++ c.2.toList) 32
def checkDk (sk : SecretKey) : Bool := hPk sk.2.1 == sk.2.2.1
def prf (eta : Nat) (seed : Seed) (nonce : Nat) :=
  Keccak.shake256 (seed.toList ++ [nonce.toUInt8]) (64 * eta)

end MLKEM.Models.Gaudi
