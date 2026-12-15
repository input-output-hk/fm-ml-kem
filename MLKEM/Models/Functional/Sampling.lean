import MLKEM.Models.Gaudi.Primitives

/-! Functional rejection sampling. An Option result of none denotes divergence
of the least fixed point. There is no block limit or failure sentinel. -/

namespace MLKEM.Models.Functional
open Models.Gaudi

/-- All admissible 12-bit values in one SHAKE128 block, in stream order. -/
def accepted (block : Bytes 168) : List Coeff :=
  let values := (List.range 56).flatMap fun i =>
    let (a, b) := candidates block (3 * i)
    [a, b]
  values.filterMap fun v => if v < q then some (v : Coeff) else none

variable [Keccak]

/-- Retain exactly the first 256 accepted coefficients, including when a
triple of bytes yields two candidates and only the first one is needed. -/
def fillPoly (cursor : State) (acc : List Coeff) : Option Poly :=
  if h : 256 ≤ acc.length then
    some ⟨(acc.take 256).toArray, by simp [List.length_take_of_le h]⟩
  else
    let (next, block) := Keccak.shake128Squeeze cursor
    fillPoly next (acc ++ accepted block)
partial_fixpoint

def sampleNTT (rho : Seed) (x y : Nat) : Option Poly :=
  fillPoly (initXof rho x y) []

variable [Params]

def matrix (rho : Seed) (transpose : Bool) : Option PolyMat :=
  Vector.ofFnM fun i => Vector.ofFnM fun j =>
    if transpose then sampleNTT rho i.val j.val else sampleNTT rho j.val i.val

end MLKEM.Models.Functional
