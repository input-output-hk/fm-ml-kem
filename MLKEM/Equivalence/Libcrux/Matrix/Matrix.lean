import MLKEM.Equivalence.Libcrux.Matrix.MatrixOuter
import MLKEM.Equivalence.Gaudi.GaudiMatrix

/-! Portable matrix expansion refines the pure matrix for all ranks.
The Rust flag selects the destination indices. The pure flag selects
the order of the two bytes appended to the seed. -/

namespace MLKEM.Equivalence.Libcrux.Matrix
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

open KeyGeneration (hasher config)

variable [p : Params] [Keccak]

abbrev K := (config p).rank

omit [Keccak] in
theorem configValid : Valid K := by
  rcases p with ⟨_ | _ | _⟩ <;> simp [Valid, K, config]

omit [Keccak] in
theorem rankEq : K.val = kvec := by
  rcases p with ⟨_ | _ | _⟩ <;> rfl

def Represents (m : PolyMat) (v : Mat K) :=
  ∀ i j : Fin kvec, Rep (m[i.val][j.val]) (atIdx (atIdx v (i.cast rankEq.symm)) (j.cast rankEq.symm))

def Matches (expected : Option PolyMat) (actual : Result (Mat K)) :=
  match expected with
  | none => actual = Result.div
  | some m => ∃ v, actual = Result.ok v ∧ Represents m v

theorem entrywise (rho : Seed) (t : Bool) (m : PolyMat) :
    Models.Functional.matrix rho t = some m ↔
      ∀ i j : Fin kvec, Gaudi.cell rho t i.val j.val = some (m[i.val][j.val]) := by
  change (Vector.ofFnM fun i : Fin kvec => Gaudi.row rho t i.val) = some m ↔ _
  rw [Gaudi.ofFnSome]
  constructor
  · intro h i j
    exact (Gaudi.ofFnSome (Gaudi.cell rho t i.val) _).mp (h i.val i.isLt) j.val j.isLt
  · intro h i hi
    exact (Gaudi.ofFnSome (Gaudi.cell rho t i) _).mpr (fun j hj => h ⟨i, hi⟩ ⟨j, hj⟩)

theorem missingEntry (rho : Seed) (t : Bool) (bad : Missing K rho) :
    Models.Functional.matrix rho (!t) = none := by
  obtain ⟨i, j, h⟩ := bad
  cases eq : Models.Functional.matrix rho (!t) with
  | none => rfl
  | some m =>
    have ok := (entrywise _ _ _).mp eq
    cases t
    · have e := ok (i.cast rankEq) (j.cast rankEq)
      simp [Gaudi.cell, h] at e
    · have e := ok (j.cast rankEq) (i.cast rankEq)
      simp [Gaudi.cell, h] at e

theorem matrixResult (rho : Seed) (t : Bool) (v : Mat K) (h : Placed rho t K.val v) :
    ∃ m, Models.Functional.matrix rho (!t) = some m ∧ Represents m v := by
  have H (i j : Fin kvec) :
      ∃ x, Gaudi.cell rho (!t) i.val j.val = some x ∧
        Rep x (atIdx (atIdx v (i.cast rankEq.symm)) (j.cast rankEq.symm)) := by
    cases t
    · exact h (i.cast rankEq.symm) (j.cast rankEq.symm) (i.cast rankEq.symm).isLt
    · exact h (j.cast rankEq.symm) (i.cast rankEq.symm) (j.cast rankEq.symm).isLt
  choose x hx hv using H
  refine ⟨Vector.ofFn (fun i => Vector.ofFn (x i)), (entrywise _ _ _).mpr ?_, ?_⟩
  · intro i j
    simpa using hx i j
  · intro i j
    simpa using hv i j

theorem sampleMatrix (hashes : Shake128Agreement) (rho : Seed) (t : Bool)
    (a : Padded) (ha : PaddedSeed rho a) (initial : Mat K) :
    Matches (Models.Functional.matrix rho (!t)) (matrix.sample_matrix_A ops (hasher K) initial a t) := by
  rcases outer hashes configValid rho a ha t ⟨0#usize, K⟩ initial rfl
      (by simp) (by intro i j hi; simp at hi) with ⟨div, bad⟩ | ⟨v, ret, h⟩
  · rw [missingEntry rho t bad]
    exact div
  · obtain ⟨m, eq, hm⟩ := matrixResult rho t v h
    rw [eq]
    exact ⟨_, ret, hm⟩

/-- The two models use opposite transpose flags. The result relation
compares every portable coefficient with the canonical field representative. -/
theorem expand (hashes : Shake128Agreement) (rho : Seed) (t : Bool)
    (s : Slice U8) (hs : s.val = rho.toList.map byte) (initial : Mat K) :
    Matches (Models.Functional.matrix rho (!t)) (do
      let a ← utils.into_padded_array 34#usize s
      matrix.sample_matrix_A ops (hasher K) initial a t) := by
  obtain ⟨a, eq, ha⟩ := spec_imp_exists (pad rho s hs)
  rw [eq, bind_tc_ok]
  exact sampleMatrix hashes rho t a ha initial

end MLKEM.Equivalence.Libcrux.Matrix
