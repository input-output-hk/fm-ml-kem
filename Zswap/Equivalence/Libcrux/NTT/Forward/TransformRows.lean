import Zswap.Equivalence.Libcrux.NTT.Forward.TransformMath

/-! A prefix of completed vectors with a bound on each intermediate coefficient. -/

namespace Zswap.Equivalence.Libcrux.Transform
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable


def Rows (m p : Nat) (f g : Poly) (k : Nat) (x : RE) : Prop :=
  ∀ j (hj : j < 16), if j < k then Block p (values g j) (row x j hj)
    else Block m (values f j) (row x j hj)

variable {m p k : Nat} {f g : Poly} {x : RE}

theorem rowsStart (h : Binomial.Centered m f x) : Rows m p f g 0 x := by
  intro j hj
  rw [if_neg (by omega)]
  exact h j hj (by scalar_tac)

theorem rowsEnd (h : Rows m p f g 16 x) : Binomial.Centered p g x := by
  intro j hj _
  have a := h j hj
  rwa [if_pos hj] at a

theorem rowsNext (i : Usize) (v : PV) (h : Rows m p f g i.val x)
    (hv : Block p (values g i.val) v) :
    Rows m p f g (i.val+1) ⟨x.coefficients.set i v⟩ := by
  intro j hj
  simp only [row, Matrix.atSet]
  by_cases e : j = i.val
  · subst j
    simpa using hv
  · simp only [if_neg e, show j < i.val+1 ↔ j < i.val by omega]
    exact h j hj

end Zswap.Equivalence.Libcrux.Transform
