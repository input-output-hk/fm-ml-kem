import MLKEM.Models.Functional.Sampling

/-! The first squeeze in portable Rust consumes three blocks together.
Two blocks can contribute at most 224 coefficients, so batching these
three steps is valid for every hash stream, even a divergent one. -/

namespace MLKEM.Equivalence.Libcrux
open Models.Gaudi Models.Functional

theorem acceptedLength (block : Bytes 168) : (accepted block).length ≤ 112 := by
  unfold accepted
  refine (List.length_filterMap_le _ _).trans ?_
  simp [List.length_flatMap, List.map_const']

variable [Keccak]

private theorem squeeze (s : State) (acc : List Coeff) (h : acc.length < 256) :
    fillPoly s acc =
      fillPoly (Keccak.shake128Squeeze s).1 (acc ++ accepted (Keccak.shake128Squeeze s).2) := by
  rw [FIPS203.fillPoly.eq_1, dif_neg (Nat.not_le.mpr h)]

theorem firstThreeBlocks (s : State) :
    fillPoly s [] =
      let (s₁, b₁) := Keccak.shake128Squeeze s
      let (s₂, b₂) := Keccak.shake128Squeeze s₁
      let (s₃, b₃) := Keccak.shake128Squeeze s₂
      fillPoly s₃ (accepted b₁ ++ accepted b₂ ++ accepted b₃) := by
  let first := Keccak.shake128Squeeze s
  let second := Keccak.shake128Squeeze first.1
  have one := acceptedLength first.2
  have two := acceptedLength second.2
  rw [squeeze s [] (by decide), List.nil_append,
      squeeze first.1 (accepted first.2) (by omega),
      squeeze second.1 (accepted first.2 ++ accepted second.2) (by rw [List.length_append]; omega)]

end MLKEM.Equivalence.Libcrux
