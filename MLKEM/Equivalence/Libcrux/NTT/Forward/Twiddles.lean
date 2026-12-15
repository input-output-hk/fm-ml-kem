import MLKEM.Equivalence.Libcrux.NTT.Forward.TransformBlocks

/-! The table in the extracted code uses bit-reversed powers of 17
in Montgomery form, including the entry used for each base product. -/

namespace MLKEM.Equivalence.Libcrux.Transform
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

def root (i : Nat) : Coeff := zroot ^ br i

theorem table : ∀ i : Fin 128,
    Twiddle (root i.val) polynomial.ZETAS_TIMES_MONTGOMERY_R.val[i.val]! := by
  unfold Twiddle
  decide +kernel

theorem zeta (i : Usize) (hi : i.val < 128) :
    polynomial.zeta i ⦃ r => Twiddle (root i.val) r ⦄ := by
  unfold polynomial.zeta
  step as ⟨x, hx⟩
  have t := table ⟨i.val, hi⟩
  rw [getElem!_pos polynomial.ZETAS_TIMES_MONTGOMERY_R.val i.val (by scalar_tac)] at t
  rw [hx]
  exact t

end MLKEM.Equivalence.Libcrux.Transform
