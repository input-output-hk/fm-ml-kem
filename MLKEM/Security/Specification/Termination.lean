import MLKEM.Security.Specification.Experiments.Games
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-! Correctness.ec, kyber_terminates. A finite permutation revisits the
absorbed state. The padded block at that point contains an aligned
group of zeros. No finite cutoff on the rejection sampler is needed. -/

namespace MLKEM.Security.Specification.Sampling
open Models.Gaudi Models.Functional
variable [Keccak]

def step (s : State) : State := (Keccak.shake128Squeeze s).1
def block (s : State) : Bytes 168 := (Keccak.shake128Squeeze s).2

/-- Two obligations at the abstract SHAKE128 boundary, following Formosa's
convention of permuting before output. -/
structure ShakeFacts : Prop where
  perm : Function.Injective step
  padding : ∀ (input : List UInt8), input.length = 34 → ∀ s,
    step s = Keccak.shake128Absorb input →
    (block s).getD 36 0 = 0 ∧ (block s).getD 37 0 = 0 ∧ (block s).getD 38 0 = 0

private theorem positive (s : State) (h : (block s).getD 36 0 = 0 ∧
    (block s).getD 37 0 = 0 ∧ (block s).getD 38 0 = 0) :
    0 < (accepted (block s)).length := by
  have ha : (candidates (block s) (3 * 12)).1 = 0 := by
    change ((block s).getD 36 0).toNat + 256 * (((block s).getD 37 0).toNat % 16) = 0
    rw [h.1, h.2.1]; rfl
  suffices (0 : Coeff) ∈ accepted (block s) from List.length_pos_of_mem this
  refine List.mem_filterMap.mpr ⟨0, ?_, by decide⟩
  refine List.mem_flatMap.mpr ⟨12, List.mem_range.mpr (by decide), ?_⟩
  exact List.mem_cons.mpr (.inl ha.symm)

private theorem more {s : State} {xs : List Coeff} (h : fillPoly s xs = none) :
    xs.length < 256 ∧ fillPoly (step s) (xs ++ accepted (block s)) = none := by
  rw [FIPS203.fillPoly.eq_1] at h
  split at h
  · contradiction
  · exact ⟨by omega, h⟩

private theorem advance (n : ℕ) {s : State} {xs : List Coeff} (h : fillPoly s xs = none) :
    ∃ ys, xs.length ≤ ys.length ∧ fillPoly (step^[n] s) ys = none := by
  induction n generalizing xs s with
  | zero => exact ⟨xs, le_rfl, h⟩
  | succ n ih =>
    obtain ⟨ys,hy,hd⟩ := ih (more h).2
    exact ⟨ys, le_trans (by simp) hy, hd⟩

omit [Keccak] in
private theorem state_finite : Finite State := by
  refine Finite.of_injective (fun v : State => fun i : Fin 25 => v[i.val].toFin) ?_
  intro v w h
  apply Vector.ext
  intro i hi
  exact congrArg UInt64.ofFin (congrFun h ⟨i,hi⟩)

theorem kyber_terminates (facts : ShakeFacts) (rho : Seed) (i j : Nat) :
    ∃ a, sampleNTT rho i j = some a := by
  letI := state_finite
  let s := initXof rho i j
  obtain ⟨n,hn,hs⟩ := facts.perm.mem_periodicPts s
  cases n with
  | zero => omega
  | succ n =>
    change step^[n + 1] s = s at hs
    rw [Function.iterate_succ_apply'] at hs
    have hp := positive _ (facts.padding (rho.toList ++ [i.toUInt8,j.toUInt8]) (by simp) _ hs)
    cases h : fillPoly s [] with
    | some a => exact ⟨a,h⟩
    | none =>
      have grow (k : ℕ) : ∃ xs : List Coeff, k ≤ xs.length ∧ fillPoly s xs = none := by
        induction k with
        | zero => exact ⟨[],le_rfl,h⟩
        | succ k ih =>
          obtain ⟨xs,hx,hd⟩ := ih
          obtain ⟨ys,hy,hd'⟩ := advance n hd
          have hr := (more hd').2
          rw [hs] at hr
          exact ⟨_, by rw [List.length_append]; omega, hr⟩
      obtain ⟨xs,hx,hd⟩ := grow 256
      exact False.elim (Nat.not_le.mpr (more hd).1 hx)

omit [Keccak] in
private theorem all_some {α : Type} {n : Nat} (f : Fin n → Option α)
    (h : ∀ i, ∃ a, f i = some a) : ∃ v, Vector.ofFnM f = some v := by
  induction n with
  | zero => rw [Vector.ofFnM_zero]; exact ⟨_,rfl⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih (fun i => f i.castSucc) (fun i => h i.castSucc)
    obtain ⟨a,ha⟩ := h (Fin.last n)
    rw [Vector.ofFnM_succ]
    exact ⟨v.push a, by simp [hv,ha]⟩

theorem matrixTotal [Params] (facts : ShakeFacts) : MatrixTotal := by
  intro rho tr
  apply all_some
  intro i
  apply all_some
  intro j
  cases tr <;> exact kyber_terminates facts rho _ _

end MLKEM.Security.Specification.Sampling
