import Zswap.Security.Specification.FO_UU.IndependentKey.IndependentKey
import Zswap.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt} with glob RA

variable [Countable ciphertext]

-- EC: proc. seq 17 : true (1%r) (1%r/2%r) (0%r) (0%r).
-- Unfold the oracle initialization and discharge losslessness of the three callbacks.
theorem G3adv_half (mem : VariableAssignment)
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    Pr[ Gm3(H2(FunRO),UU2,A).main_0adv () @ &mem : §res ] = 1/2 := by
  byphoare
  phoare_proc
  phoare_seq 17 : (True) (1) (1/2) (0) (0) (True)
  case invariant => exact hoareStmt_true _ _
  case first_E =>
    simp only [ENNReal.ofReal_one, indicatorE_true]
    islossless
    · apply @A_ll _ ⟨by fp_finite,by fp_disjoint⟩ _ ⟨by fp_finite,by fp_disjoint⟩
      all_goals islossless
    · simp only [FunRO]; phoare_proc; stmt_wp
      phoare_while (True) ((§l).length)
      · intro z; phoare_auto
        rintro (_|⟨x,l⟩) <;> simp [randd_ll]; grind
      phoare_auto
  case first_notE =>
    simp only [ENNReal.ofReal_zero]
    phoare_hoare; simp only [not_not]; exact hoareStmt_true _ _
  case second_E =>
    phoare_auto
    intro bad b' _
    cases bad <;> cases b' <;>
      simp [indicatorE, dbool, uniform_expected] <;>
      first | rw [← mul_div_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_div]
            | rw [ENNReal.mul_inv_cancel (by norm_num) (by simp), one_div]
  case second_notE =>
    simp only [ENNReal.ofReal_zero]
    phoare_hoare; hoare_auto

theorem G3adv (mem : VariableAssignment)
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    Pr[ Gm3(H2(FunRO),UU2,A).main () @ &mem : §res ] = 1/2 := by
  rw [G3adv_eq mem, G3adv_half mem A_ll]

end
end Zswap.Security.Specification.FO_UU
