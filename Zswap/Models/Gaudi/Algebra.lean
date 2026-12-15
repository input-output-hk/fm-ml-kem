import Mathlib.Data.ZMod.Basic

/-! Parameters.ec, GFq.ec, Rq.ec and VecMat.ec. The three constructors enforce
the parameter-set restriction. Fixed arrays use Vector, indices use naturals,
and field elements use canonical residues. The transform is the closed sum
from Rq.ec, not the layered transform of the Rust implementation. -/

namespace Zswap.Models.Gaudi

inductive Variant where
  | mlkem512 | mlkem768 | mlkem1024
  deriving DecidableEq, Repr

class Params where
  variant : Variant

abbrev params512 : Params := ⟨.mlkem512⟩
abbrev params768 : Params := ⟨.mlkem768⟩
abbrev params1024 : Params := ⟨.mlkem1024⟩

abbrev q : Nat := 3329
abbrev Coeff := ZMod q
abbrev Poly := Vector Coeff 256
abbrev IPoly := Vector Nat 256
abbrev Bytes (n : Nat) := Vector UInt8 n

-- floor(x + 1/2), evaluated on the exact rational numerator and denominator.
def roundRatio (num den : Nat) := (2 * num + den) / (2 * den)
def compress (d : Nat) (x : Coeff) := roundRatio (x.val * 2^d) q % 2^d
def decompress (d y : Nat) : Coeff := (roundRatio (y * q) (2^d) : Nat)

def zeroPoly : Poly := Vector.replicate 256 0
def polyAdd : Poly → Poly → Poly := Vector.zipWith (· + ·)
def polyNeg : Poly → Poly := Vector.map Neg.neg

def br (x : Nat) : Nat :=
  (List.range 7).foldl (fun r i => 2*r + x / 2^i % 2) 0

def zroot : Coeff := 17

def sum128 (f : Nat → Coeff) : Coeff := ((List.range 128).map f).sum

def ntt (p : Poly) : Poly :=
  Vector.ofFn fun i =>
    sum128 fun j =>
      p.getD (2*j + i.val % 2) 0 * zroot ^ ((2 * br (i.val / 2) + 1) * j)

def invntt (p : Poly) : Poly :=
  Vector.ofFn fun i =>
    sum128 fun j =>
      (128 : Coeff)⁻¹ * p.getD (2*j + i.val % 2) 0 *
        (zroot⁻¹) ^ ((2 * br j + 1) * (i.val / 2))

def cmplxMul (a b : Coeff × Coeff) (z : Coeff) : Coeff × Coeff :=
  (a.2 * b.2 * z + a.1 * b.1, a.1 * b.2 + a.2 * b.1)

def basemul (a b : Poly) : Poly :=
  Vector.ofFn fun i =>
    let j := i.val / 2
    let pair := fun (p : Poly) => (p.getD (2*j) 0, p.getD (2*j+1) 0)
    let c := cmplxMul (pair a) (pair b) (zroot ^ (2 * br j + 1))
    if i.val % 2 = 0 then c.1 else c.2

variable [Params]

def kvec : Nat := match Params.variant with
  | .mlkem512 => 2
  | .mlkem768 => 3
  | .mlkem1024 => 4

def du : Nat := if Params.variant = .mlkem1024 then 11 else 10
def dv : Nat := if Params.variant = .mlkem1024 then 5 else 4
def eta1 : Nat := if Params.variant = .mlkem512 then 3 else 2
def eta2 : Nat := 2

abbrev PolyVec := Vector Poly kvec
abbrev PolyMat := Vector PolyVec kvec
def zeroVec : PolyVec := Vector.replicate kvec zeroPoly
def zeroMat : PolyMat := Vector.replicate kvec zeroVec

def setEntry (a : PolyMat) (i j : Nat) (c : Poly) : PolyMat :=
  a.setIfInBounds i ((a.getD i zeroVec).setIfInBounds j c)

def nttv : PolyVec → PolyVec := Vector.map ntt
def invnttv : PolyVec → PolyVec := Vector.map invntt
def vecAdd : PolyVec → PolyVec → PolyVec := Vector.zipWith polyAdd

def nttDotp (v w : PolyVec) : Poly :=
  (Vector.zipWith basemul v w).toList.foldr polyAdd zeroPoly

def nttMmul (m : PolyMat) (v : PolyVec) : PolyVec :=
  m.map fun row => nttDotp row v

end Zswap.Models.Gaudi
