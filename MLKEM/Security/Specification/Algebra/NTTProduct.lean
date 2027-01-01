import MLKEM.Security.Specification.Algebra.NTTInverse
import MLKEM.Security.Specification.Algebra.RqBasic
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Rq.ec, mul_lift and Correctness.ec, mul_comm_ntt. Evaluate the
negacyclic convolution in any algebra with X^256 = -1, then specialize
to the 128 quadratic factors used by basemul. -/

namespace MLKEM.Security.Specification.Rq
open Models.Gaudi

def term (a b : Poly) (i j : ℕ) :=
  if j ≤ i then a.getD j 0 * b.getD (i-j) 0 else -(a.getD j 0 * b.getD (256+i-j) 0)

theorem mul_at (a b : Poly) (i : ℕ) (hi : i < 256) :
    (mul a b).getD i 0 = ∑ j ∈ Finset.range 256, term a b i j := by
  rw [at_index _ _ hi, mul, Vector.getElem_ofFn, ← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range]
  generalize List.range 256 = l
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldr_cons, ih, List.map_cons, List.sum_cons, term]
    split <;> simp [sub_eq_add_neg, add_comm]

section
variable {S : Type} [CommRing S] (C : Coeff →+* S) (x : S)

def eval (p : Poly) : S := ∑ i ∈ Finset.range 256, C (p.getD i 0) * x ^ i

private theorem shift (hx : x^256 = -1) (a b : Poly) (j : ℕ) (hj : j < 256) :
    (∑ i ∈ Finset.range 256, C (term a b i j) * x ^ i) =
    C (a.getD j 0) * x ^ j * eval C x b := by
  rw [eval, Finset.mul_sum, Finset.sum_range, Finset.sum_range]
  symm
  refine Fintype.sum_equiv (Equiv.addLeft (⟨j,hj⟩ : Fin 256)) _ _ ?_
  intro i
  have he : ((Equiv.addLeft (⟨j,hj⟩ : Fin 256)) i).val = (j+i.val)%256 := rfl
  rw [he, term]
  by_cases h : j+i.val < 256
  · rw [Nat.mod_eq_of_lt h, if_pos (by omega), Nat.add_sub_cancel_left, map_mul, pow_add]
    ring
  · rw [show (j+i.val)%256 = j+i.val-256 by omega, if_neg (by omega),
      show 256+(j+i.val-256)-j = i.val by omega, map_neg, map_mul]
    have hp : x^j * x^i.val = -x^(j+i.val-256) := by
      rw [← pow_add, show j+i.val = 256+(j+i.val-256) by omega, pow_add, hx]
      simp
    rw [mul_mul_mul_comm, hp]
    ring

theorem eval_mul (hx : x^256 = -1) (a b : Poly) :
    eval C x (mul a b) = eval C x a * eval C x b := by
  unfold eval
  calc
    _ = ∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 256, C (term a b i j) * x ^ i := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_at a b i (Finset.mem_range.mp hi), map_sum, Finset.sum_mul]
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j hj => shift C x hx a b j (Finset.mem_range.mp hj)

end


private theorem split_sum {S : Type} [CommRing S] (f : ℕ → S) (n : ℕ) :
    (∑ j ∈ Finset.range (2*n), f j) =
    (∑ j ∈ Finset.range n, f (2*j)) + (∑ j ∈ Finset.range n, f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ, Finset.sum_range_succ]
    ring

abbrev Factor (i : ℕ) := QuadraticAlgebra Coeff (point i) 0

def pairAt (p : Poly) (i : ℕ) : Factor i := ⟨p.getD (2*i) 0, p.getD (2*i+1) 0⟩

open scoped QuadraticAlgebra

theorem omega_sq (i : ℕ) : (ω : Factor i)^2 = algebraMap Coeff (Factor i) (point i) := by
  rw [sq, QuadraticAlgebra.omega_mul_omega_eq_mk]; rfl

theorem omega256 (i : ℕ) : (ω : Factor i)^256 = -1 := by
  rw [show 256 = 2*128 by rfl, pow_mul, omega_sq, ← map_pow, point128, map_neg, map_one]

theorem eval_ntt (p : Poly) (i : ℕ) (hi : i < 128) :
    eval (algebraMap Coeff (Factor i)) ω p = pairAt (ntt p) i := by
  let C := algebraMap Coeff (Factor i)
  have he (j : ℕ) : (ω : Factor i)^(2*j) = C (point i ^ j) := by
    rw [pow_mul, omega_sq, map_pow]
  change eval C ω p = _
  rw [eval, split_sum (fun j => C (p.getD j 0) * ω ^ j) 128]
  simp only [pow_succ, he, ← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum]
  rw [pairAt, at_index _ _ (by omega), at_index _ _ (by omega),
    ntt, Vector.getElem_ofFn, Vector.getElem_ofFn,
    show 2*i%2 = 0 by omega, show (2*i+1)%2 = 1 by omega,
    show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega]
  simp only [sum128_eq, pow_mul, point, Nat.add_zero]
  have mk (x y : Coeff) : C x + C y * ω = (⟨x, y⟩ : Factor i) := by
    rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
  exact mk _ _

theorem pair_mul (a b : Poly) (i : ℕ) (hi : i < 128) :
    pairAt (basemul a b) i = pairAt a i * pairAt b i := by
  rw [pairAt, at_index _ _ (by omega), at_index _ _ (by omega),
    basemul, Vector.getElem_ofFn, Vector.getElem_ofFn,
    show 2*i%2 = 0 by omega, show (2*i+1)%2 = 1 by omega,
    show 2*i/2 = i by omega, show (2*i+1)/2 = i by omega]
  unfold pairAt
  rw [QuadraticAlgebra.mk_mul_mk]
  ext <;> simp [cmplxMul, point]
  ring

theorem pair_ext {a b : Poly} (h : ∀ i, i < 128 → pairAt a i = pairAt b i) : a = b := by
  apply Vector.ext
  intro i hi
  have hp := h (i/2) (by omega)
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · have hh := congrArg QuadraticAlgebra.re hp
    simpa only [pairAt, show 2*(i/2) = i by omega, at_index _ _ hi] using hh
  · have hh := congrArg QuadraticAlgebra.im hp
    simpa only [pairAt, show 2*(i/2)+1 = i by omega, at_index _ _ hi] using hh

theorem mul_comm_ntt (a b : Poly) : ntt (mul a b) = basemul (ntt a) (ntt b) := by
  apply pair_ext
  intro i hi
  rw [pair_mul _ _ _ hi, ← eval_ntt _ _ hi, ← eval_ntt _ _ hi, ← eval_ntt _ _ hi,
    eval_mul _ _ (omega256 i)]

end MLKEM.Security.Specification.Rq
