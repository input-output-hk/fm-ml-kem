import Zswap.Models.Gaudi.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-! Correctness.ec, invnttK and nttK. The odd powers of 17 are distinct
roots of X^128 + 1. Orthogonality gives the right inverse. Finiteness of
the polynomial space then gives the left inverse. -/

namespace Zswap.Security.Specification.Rq
open Models.Gaudi
open scoped BigOperators

local instance prime : Fact (Nat.Prime q) := ⟨by norm_num [q]⟩

theorem root128 : zroot ^ 128 = -1 := by decide +kernel

theorem primitive : IsPrimitiveRoot zroot 256 := by
  have hd : orderOf zroot ∣ 2^8 := orderOf_dvd_of_pow_eq_one (by decide +kernel)
  obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  rw [IsPrimitiveRoot.iff_orderOf, he]
  by_cases h : i = 8
  · rw [h]
    rfl
  · have hh : orderOf zroot ∣ 128 := by
      rw [he]; exact pow_dvd_pow 2 (show i ≤ 7 by omega)
    have bad : zroot ^ 128 = 1 := orderOf_dvd_iff_pow_eq_one.mp hh
    exact False.elim ((by decide +kernel : zroot ^ 128 ≠ 1) bad)

def point (i : ℕ) := zroot ^ (2 * br i + 1)

theorem reversal : ∀ i : Fin 128, br i < 128 ∧ br (br i) = i.val := by decide +kernel

theorem point_inj {i j : ℕ} (hi : i < 128) (hj : j < 128) (e : point i = point j) :
    i = j := by
  obtain ⟨bi,ri⟩ : br i < 128 ∧ br (br i) = i := reversal ⟨i,hi⟩
  obtain ⟨bj,rj⟩ : br j < 128 ∧ br (br j) = j := reversal ⟨j,hj⟩
  have he := primitive.pow_inj (i := 2*br i+1) (j := 2*br j+1) (by omega) (by omega) e
  have eq : br i = br j := by omega
  rw [← ri, ← rj, eq]

theorem point128 (i : ℕ) : point i ^ 128 = -1 := by
  rw [point, ← pow_mul, Nat.mul_comm, pow_mul, root128, pow_add, pow_mul]
  simp

theorem point_ne (i : ℕ) : point i ≠ 0 := by
  exact pow_ne_zero _ (by decide : zroot ≠ 0)

theorem orthogonal {i j : ℕ} (hi : i < 128) (hj : j < 128) (hne : j ≠ i) :
    (∑ k ∈ Finset.range 128, (point j)⁻¹ ^ k * point i ^ k) = 0 := by
  simp only [← mul_pow]
  have h : (point j)⁻¹ * point i ≠ 1 := by
    intro he
    exact hne (point_inj hj hi ((inv_mul_eq_one₀ (point_ne j)).mp he))
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h)
  rw [geom_sum_mul, mul_pow, inv_pow, point128, point128]
  simp

theorem sum128_eq (f : ℕ → Coeff) : sum128 f = ∑ i ∈ Finset.range 128, f i := by
  rw [sum128, ← List.sum_toFinset f List.nodup_range, List.toFinset_range]

private theorem inverse_sum (f : ℕ → Coeff) (i : ℕ) (hi : i < 128) :
    (∑ k ∈ Finset.range 128, (∑ j ∈ Finset.range 128,
      (128 : Coeff)⁻¹ * f j * (point j)⁻¹ ^ k) * point i ^ k) = f i := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · simp only [← Finset.mul_sum, ← mul_pow, inv_mul_cancel₀ (point_ne i), one_pow,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [← mul_assoc, show (128 : Coeff)⁻¹ * (↑(128 : ℕ) : Coeff) = 1 by decide +kernel, one_mul]
  · intro j hj hne
    rw [← Finset.mul_sum, ← Finset.mul_sum, orthogonal hi (Finset.mem_range.mp hj) hne]
    simp
  · simp [hi]

theorem at_index {α : Type} {n i : ℕ} (v : Vector α n) (a : α) (h : i < n) :
    v.getD i a = v[i] := by
  unfold Vector.getD Array.getD
  rw [dif_pos (by simpa using h)]
  rfl

theorem nttK (p : Poly) : ntt (invntt p) = p := by
  apply Vector.ext
  intro i hi
  rw [ntt, Vector.getElem_ofFn, sum128_eq]
  have hb : i / 2 < 128 := by omega
  have he : 2 * (i / 2) + i % 2 = i := by omega
  refine Eq.trans ?_ ((inverse_sum (fun j => p.getD (2*j + i%2) 0) _ hb).trans ?_)
  · apply Finset.sum_congr rfl
    intro k hk
    have hl := Finset.mem_range.mp hk
    have hb' : 2*k + i%2 < 256 := by omega
    rw [at_index _ _ hb', invntt, Vector.getElem_ofFn, sum128_eq,
      show (2*k+i%2)%2 = i%2 by omega, show (2*k+i%2)/2 = k by omega]
    simp only [point, pow_mul, inv_pow]
  · rw [he, at_index _ _ hi]

theorem invnttK (p : Poly) : invntt (ntt p) = p := by
  letI : Finite Poly := Finite.of_injective (fun v : Poly => fun i : Fin 256 => v[i.val])
    (by intro a b h; exact Vector.ext fun i hi => congrFun h ⟨i,hi⟩)
  have hs : Function.Surjective ntt := fun v => ⟨invntt v, nttK v⟩
  exact (Finite.injective_iff_surjective.mpr hs) (nttK (ntt p))

end Zswap.Security.Specification.Rq
