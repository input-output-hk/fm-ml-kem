import GaudisCrypt.Lib.EC.DList
import GaudisCrypt.Lib.EC.IsUniform
import Mathlib.Data.Matrix.Mul

/-! Matrix.ec and MLWE.ec, lines 34–81. A vector is a tuple on Fin n.
Build its law recursively, with independent head and tail. A matrix
is sampled by the same construction applied to rows. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.MLWE
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {R : Type}

abbrev Vec (n : ℕ) (R : Type) := Fin n → R
abbrev Mat (n : ℕ) (R : Type) := Matrix (Fin n) (Fin n) R

noncomputable def dvector (d : SubProbability R) : (n : ℕ) → SubProbability (Vec n R)
  | 0 => dunit Fin.elim0
  | n+1 => dprod d (dvector d n) >>= fun p => pure (Fin.consEquiv (fun _ => R) p)

variable {d : SubProbability R}

theorem dvector_ll (hd : is_lossless d) (n : ℕ) : is_lossless (dvector d n) := by
  induction n with
  | zero => exact dunit_ll _
  | succ n ih =>
    rw [is_lossless_iff_expected, dvector, SubProbability.expected_bind]
    simp only [expected_pure]
    exact (is_lossless_iff_expected _).mp (dprod_ll hd ih)

theorem dvector1E (d : SubProbability R) {n : ℕ} (x : Vec n R) :
    (dvector d n).1 {x} = ∏ i, d.1 {x i} := by
  induction n with
  | zero =>
    rw [dvector, mu1_eq_expected, dunit, expected_pure, if_pos (Subsingleton.elim _ _)]
    simp
  | succ n ih =>
    let f := Fin.consEquiv (n := n) (fun _ => R)
    obtain ⟨⟨a, y⟩, rfl⟩ := f.surjective x
    rw [dvector, map_mu1_inj _ f.injective, dprod1E, ih, Fin.prod_univ_succ]
    simp [f, Fin.consEquiv]

theorem dvector_fu (hd : is_full d) (n : ℕ) : is_full (dvector d n) := by
  intro x
  rw [dvector1E]
  exact pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun i _ => (hd (x i)).ne')

theorem dvector_funi (hd : is_funiform d) (n : ℕ) : is_funiform (dvector d n) := by
  intro x y
  rw [dvector1E, dvector1E]
  exact Finset.prod_congr rfl fun _ _ => hd _ _

noncomputable def dmatrix (d : SubProbability R) (n : ℕ) : SubProbability (Mat n R) :=
  dvector (dvector d n) n

theorem dmatrix_ll (hd : is_lossless d) (n : ℕ) : is_lossless (dmatrix d n) :=
  dvector_ll (dvector_ll hd n) n

theorem dmatrix_fu (hd : is_full d) (n : ℕ) : is_full (dmatrix d n) :=
  dvector_fu (dvector_fu hd n) n

theorem dmatrix_funi (hd : is_funiform d) (n : ℕ) : is_funiform (dmatrix d n) :=
  dvector_funi (dvector_funi hd n) n

end MLKEM.Security.Specification.MLWE
