import Zswap.Equivalence.Libcrux.Matrix.MatrixInsert

/-! Propagate a divergent row or accumulate a matrix of sampled entries. -/

namespace Zswap.Equivalence.Libcrux.Matrix
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

open KeyGeneration (hasher)

variable {k : Usize} [Keccak]

def Placed (rho : Seed) (t : Bool) (n : Nat) (a : Mat k) :=
  ∀ i j : Fin k.val, i.val < n →
    ∃ p, Models.Functional.sampleNTT rho i.val j.val = some p ∧ Rep p (cell t a i j)

def Missing (k : Usize) (rho : Seed) :=
  ∃ i j : Fin k.val, Models.Functional.sampleNTT rho i.val j.val = none

theorem placedNext (rho : Seed) (t : Bool) (i : Usize) (a b : Mat k) (row : Arr RE k)
    (h : Placed rho t i.val a)
    (samples : Outputs (fun j => Models.Functional.sampleNTT rho i.val j.val) Rep row)
    (hc : Copied t i row a k.val (b, t)) :
    Placed rho t (i.val+1) b := by
  intro x y lt
  have eq : cell t b x y = _ := hc.2 x y
  rw [eq]
  by_cases e : x.val = i.val
  · rw [if_pos ⟨e, y.isLt⟩, e]
    exact samples y
  · rw [if_neg (fun h => e h.1)]
    exact h x y (by omega)

theorem outerStep (hashes : Shake128Agreement) (hk : Valid k)
    (rho : Seed) (a : Padded) (ha : PaddedSeed rho a) (t : Bool)
    (r r' : Range) (v : Mat k) (lt : r.start.val < k.val)
    (hn : Next r = .ok (some r.start, r')) (h : Placed rho t r.start.val v) :
    let cmd := matrix.sample_matrix_A_loop0.body ops (hasher k) a r v t
    (cmd = .div ∧ Missing k rho) ∨ ∃ w, cmd = .ok (.cont (r', w, t)) ∧
      Placed rho t (r.start.val+1) w := by
  obtain ⟨b, eq, hb⟩ := spec_imp_exists (seeds (k := k) rho a ha r.start)
  dsimp only
  simp only [matrix.sample_matrix_A_loop0.body, hn, bind_tc_ok, cloneSeed]
  rcases sampleRow hashes hk rho r.start b hb with ⟨div, j, hj⟩ | ⟨row, ret, ok⟩
  · refine Or.inl ⟨?_, ⟨r.start.val, lt⟩, j, hj⟩
    conv => lhs; whnf
    rw [eq]
    simp only [div]
    rfl
  · have le : k.val ≤ 16 := by rcases hk with rfl | rfl | rfl <;> scalar_tac
    obtain ⟨⟨w, z⟩, hw, hc⟩ := spec_imp_exists (insert t r.start lt le row v)
    have ez : z = t := hc.1
    subst z
    refine Or.inr ⟨w, ?_, placedNext rho t r.start v w row h ok hc⟩
    conv => lhs; whnf
    rw [eq]
    simp only [ret, bind_tc_ok]
    simp only [Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok, hw]
    rfl

theorem outer (hashes : Shake128Agreement) (hk : Valid k)
    (rho : Seed) (a : Padded) (ha : PaddedSeed rho a) (t : Bool)
    (r : Range) (v : Mat k) (he : r.end = k) (hl : r.start.val ≤ k.val)
    (h : Placed rho t r.start.val v) :
    let cmd := matrix.sample_matrix_A_loop0 ops (hasher k) r v a t
    (cmd = .div ∧ Missing k rho) ∨ ∃ w, cmd = .ok w ∧ Placed rho t k.val w := by
  generalize hn : k.val - r.start.val = n
  induction n using Nat.strong_induction_on generalizing r v with
  | h n ih =>
    obtain ⟨⟨o, r'⟩, eq, hnext, hend⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec r)
    rw [he] at hnext
    dsimp only [matrix.sample_matrix_A_loop0]
    rw [loop.eq_1]
    split at hnext
    · obtain ⟨rfl, hs⟩ := hnext
      have step := outerStep hashes hk rho a ha t r r' v (by assumption) eq h
      rcases step with ⟨div, bad⟩ | ⟨w, ret, ok⟩
      · exact Or.inl ⟨by simp only [div], bad⟩
      · simp only [ret]
        exact ih (k.val - r'.start.val) (by omega) r' w (hend.trans he)
          (by omega) (by rw [hs]; exact ok) rfl
    · obtain ⟨rfl, hs⟩ := hnext
      have endEq : r.start.val = k.val := by omega
      rw [endEq] at h
      have stop : matrix.sample_matrix_A_loop0.body ops (hasher k) a r v t =
          .ok (.done v) := by
        unfold matrix.sample_matrix_A_loop0.body
        rw [eq, bind_tc_ok]
        rfl
      exact Or.inr ⟨v, by simp only [stop], h⟩

end Zswap.Equivalence.Libcrux.Matrix
