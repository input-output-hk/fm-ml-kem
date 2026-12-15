import Zswap.Models.Gaudi.Serialization

/-! Executable specialization of the symmetric primitives in Serialization.
See Formosa's Keccakf1600_Spec.ec and Keccak1600_Orbit.ec. Lanes run
in x + 5*y order. The last padded block stays unpermuted until squeeze. -/

namespace Zswap.Models.Gaudi.FIPS202

abbrev Word := BitVec 64

def idx (x y : Fin 5) : Fin 25 := ⟨x.val + 5 * y.val, by omega⟩
def col (i : Fin 25) : Fin 5 := ⟨i.val % 5, by omega⟩
def row (i : Fin 25) : Fin 5 := ⟨i.val / 5, by omega⟩

def lane (s : State) (x y : Fin 5) : Word := s[(idx x y).val].toBitVec

def assemble (f : Fin 5 → Fin 5 → Word) : State :=
  Vector.ofFn fun i => UInt64.ofBitVec (f (col i) (row i))

def parity (s : State) (x : Fin 5) : Word :=
  lane s x 0 ^^^ lane s x 1 ^^^ lane s x 2 ^^^ lane s x 3 ^^^ lane s x 4

def delta (s : State) (x : Fin 5) : Word :=
  parity s (x - 1) ^^^ (parity s (x + 1)).rotateLeft 1

def theta (s : State) : State := assemble fun x y => lane s x y ^^^ delta s x

def offsets : Vector Nat 25 :=
  #v[0, 1, 62, 28, 27,
   36, 44, 6, 55, 20,
   3, 10, 43, 25, 39,
   41, 45, 15, 21, 8,
   18, 2, 61, 56, 14]

def rho (s : State) : State :=
  assemble fun x y => (lane s x y).rotateLeft offsets[(idx x y).val]

def pi (s : State) : State := assemble fun x y => lane s (x + 3 * y) x

def chi (s : State) : State :=
  assemble fun x y => lane s x y ^^^ (~~~(lane s (x + 1) y) &&& lane s (x + 2) y)

def iota (s : State) (rc : Word) : State :=
  assemble fun x y => lane s x y ^^^ (if x = 0 ∧ y = 0 then rc else 0)

def round (s : State) (rc : Word) : State := iota (chi (pi (rho (theta s)))) rc

def roundConstants : List Word :=
  [0x0000000000000001, 0x0000000000008082, 0x800000000000808a,
   0x8000000080008000, 0x000000000000808b, 0x0000000080000001,
   0x8000000080008081, 0x8000000000008009, 0x000000000000008a,
   0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
   0x000000008000808b, 0x800000000000008b, 0x8000000000008089,
   0x8000000000008003, 0x8000000000008002, 0x8000000000000080,
   0x000000000000800a, 0x800000008000000a, 0x8000000080008081,
   0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

def keccakF (s : State) : State := roundConstants.foldl round s

def pack (b : Nat → UInt8) (i : Nat) : UInt64 :=
  UInt64.ofNat ((b i).toNat + 256 * ((b (i+1)).toNat + 256 * ((b (i+2)).toNat +
    256 * ((b (i+3)).toNat + 256 * ((b (i+4)).toNat + 256 * ((b (i+5)).toNat +
    256 * ((b (i+6)).toNat + 256 * (b (i+7)).toNat)))))))

def output (rate : Nat) (s : State) : Bytes rate :=
  Vector.ofFn fun i =>
    UInt8.ofNat ((s.getD (i.val / 8) 0).toNat / 256 ^ (i.val % 8))

def injectBlock (s : State) (b : Nat → UInt8) : State :=
  Vector.ofFn fun i => s[i.val] ^^^ pack b (8 * i.val)

def padded (rate : Nat) (domain : UInt8) (input : List UInt8) (i : Nat) : UInt8 :=
  (if i = input.length then domain else input[i]?.getD 0) ^^^
    (if i + 1 = rate then 0x80 else 0)

def absorbBlocks (rate : Nat) (domain : UInt8) : Nat → List UInt8 → State → State
  | 0, input, s => injectBlock s (padded rate domain input)
  | n+1, input, s =>
    let next := keccakF (injectBlock s (fun i => if i < rate then input[i]?.getD 0 else 0))
    absorbBlocks rate domain n (input.drop rate) next

def absorb (rate : Nat) (domain : UInt8) (input : List UInt8) : State :=
  absorbBlocks rate domain (input.length / rate) input (Vector.replicate 25 0)

theorem absorb_short {rate : Nat} {input : List UInt8} (h : input.length < rate)
    (domain : UInt8) : absorb rate domain input =
    injectBlock (Vector.replicate 25 0) (padded rate domain input) := by
  rw [absorb, Nat.div_eq_of_lt h, absorbBlocks]

def squeeze (rate : Nat) (s : State) : State × Bytes rate :=
  let next := keccakF s
  (next, output rate next)

def blocks (rate : Nat) : Nat → State → List UInt8
  | 0, _ => []
  | n+1, s =>
    let (next, out) := squeeze rate s
    out.toList ++ blocks rate n next

def sponge (rate : Nat) (domain : UInt8) (input : List UInt8) (n : Nat) : Bytes n :=
  let bytes := blocks rate ((n + rate - 1) / rate) (absorb rate domain input)
  Vector.ofFn fun i => bytes[i.val]?.getD 0

/-- Opt in locally to keep the parametric results independent of this implementation. -/
@[implicit_reducible] def keccak : Keccak where
  sha3_256 input := sponge 136 0x06 input 32
  sha3_512 input := sponge 72 0x06 input 64
  shake256 := sponge 136 0x1f
  shake128Absorb := absorb 168 0x1f
  shake128Squeeze := squeeze 168

end Zswap.Models.Gaudi.FIPS202
