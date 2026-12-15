import GaudisCrypt.Lib.EC.IsUniform
import GaudisCrypt.Logic.PHoareRnd

/-! Fragments of EasyCrypt's Distr.ec and Mu_mem.ec for PKE_ROM.ec.
Gaudi's mu is real-valued. Use the existing discrete expectation formula
to sum singleton masses, including on types with no finite enumeration. -/

namespace GaudisCrypt.EC

variable {α : Type}

/-- EC's mu1_uni_ll at full support, the form needed by eps_msgE. -/
theorem mu1_uni_ll [Fintype α] [Nonempty α] {d : SubProbability α}
    (hu : is_uniform d) (hl : is_lossless d) (hf : is_full d) (x : α) :
    mu1 d x = 1 / Fintype.card α := by
  -- EC: rewrite dplaintext_fu /= dplaintext_ll ... MFinT.card_size_to_seq.
  rw [is_lossless_iff_expected, SubProbability.expected_eq_tsum, tsum_fintype] at hl
  have he := is_full_funiform hf hu
  have same (y : α) : d.1 {y} = d.1 {x} := he y x
  simp only [one_mul, same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hl
  apply (eq_div_iff (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card α : ℝ) ≠ 0)).2
  simpa [mu1, ENNReal.toReal_mul, mul_comm] using congrArg ENNReal.toReal hl

namespace Mu_mem

/-- EC's mu_mem_le_card. Sum over the distinct entries of the list. -/
theorem mu_mem_le_card (l : List α) (d : SubProbability α) (bd : ℝ)
    (h : ∀ x ∈ l, mu d (pred1 x) ≤ bd) [DecidableEq α] :
    mu d (fun x => x ∈ l) ≤ l.toFinset.card * bd := by
  -- EC: apply mu_mem_le ... rewrite mem_oflist.
  rw [mu, SubProbability.expected_eq_tsum,
    tsum_eq_sum (s := l.toFinset) (fun x hx => by
      simp only [List.mem_toFinset] at hx
      simp [indicatorE, hx]),
    ENNReal.toReal_sum (fun x hx => by
      simp only [indicatorE_of (List.mem_toFinset.mp hx), one_mul]
      apply mu_ne_top)]
  calc
    _ ≤ ∑ _x ∈ l.toFinset, bd := by
      apply Finset.sum_le_sum
      intro x hx
      have mem := List.mem_toFinset.mp hx
      simpa [indicatorE, mem, mu_pred1, mu1] using h x mem
    _ = _ := by simp

/-- EC's mu_mem_le_size, including repeated entries and an empty list. -/
theorem mu_mem_le_size (l : List α) (d : SubProbability α) (bd : ℝ)
    (h : ∀ x ∈ l, mu d (pred1 x) ≤ bd) : mu d (fun x => x ∈ l) ≤ (l.length : ℝ) * bd := by
  classical
  -- EC: case l=> [//=|x l mu_bound].
  cases l with
  | nil => simp [mu, indicatorE, SubProbability.expected_eq_tsum]
  | cons x l =>
    -- EC: have le0_mu: 0%r <= bd.
    have le0_mu : 0 ≤ bd := (ENNReal.toReal_nonneg).trans (h x (by simp))
    -- EC: exact/(mu_mem_le_card l d bd mu_bound).
    refine (mu_mem_le_card _ d bd h).trans ?_
    -- EC: by rewrite ler_wpmul2r // le_fromint size_undup.
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast List.toFinset_card_le (x :: l)) le0_mu

end Mu_mem
end GaudisCrypt.EC
