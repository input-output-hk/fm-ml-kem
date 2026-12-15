import Zswap.Security.Specification.MLWE.Reductions.MLWEAdversaries

/-! MLWE_PKE_Hash.ec, conclusion. Factor the identical applications
of main_theorem and correctness_theorem through kg_same. -/

set_option ec.strict true
namespace Zswap.Security.Specification.MLWE_PKE_Hash
open GaudisCrypt GaudisCrypt.EC
open scoped Classical Matrix

variable {n : ℕ} {R seed : Type} [CommRing R] [Inhabited R] [Inhabited seed]
  {randomness pkey skey plaintext ciphertext : Type}
  [Inhabited randomness] [Inhabited pkey] [Inhabited skey]
  [Inhabited plaintext] [Inhabited ciphertext]
  (cloneName : String) (params : Params (n := n) (R := R) (seed := seed) (randomness := randomness)
    (pkey := pkey) (skey := skey) (plaintext := plaintext) (ciphertext := ciphertext))

variable [DecidableEq plaintext] [Fintype plaintext] {key K : Type} [Inhabited key] [Inhabited K]
  (base : FO_UU.Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

variable (N : NoiseParams n R) {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)


noncomputable def mlweGaps (A : Adversary) (mem : VariableAssignment) : ℝ :=
    |Pr[ L.MLWE_H(B1(A)).main (false,false) @ &mem : §res ] -
      Pr[ L.MLWE_H(B1(A)).main (false,true) @ &mem : §res ]| +
    |Pr[ L.MLWE_H(B2(A)).main (true,false) @ &mem : §res ] -
      Pr[ L.MLWE_H(B2(A)).main (true,true) @ &mem : §res ]|

def CPAHybrids (A : Adversary) (mem : VariableAssignment) (k e : ℝ) : Prop :=
    |Pr[ PRG_KG.IND(PRG_KG.PRGr,D_KG(A)).main () @ &mem : §res ] -
      Pr[ PRG_KG.IND(PRG_KG.PRGi,D_KG(A)).main () @ &mem : §res ]| ≤ k ∧
    |Pr[ PRG_ENC.IND(PRG_ENC.PRGr,D_ENC(A)).main () @ &mem : §res ] -
      Pr[ PRG_ENC.IND(PRG_ENC.PRGi,D_ENC(A)).main () @ &mem : §res ]| ≤ e

def CorrHybrids (A : CORR_ADV) (mem : VariableAssignment) (k e : ℝ) : Prop :=
    |Pr[ PRG_KG.IND(PRG_KG.PRGr,DC_KG(A)).main () @ &mem : §res ] -
      Pr[ PRG_KG.IND(PRG_KG.PRGi,DC_KG(A)).main () @ &mem : §res ]| ≤ k ∧
    |Pr[ PRG_ENC.IND(PRG_ENC.PRGr,DC_ENC(A)).main () @ &mem : §res ] -
      Pr[ PRG_ENC.IND(PRG_ENC.PRGi,DC_ENC(A)).main () @ &mem : §res ]| ≤ e

section
declare module A <: Adversary {-Coins.kg, -Coins.enc}

theorem cpa_bound (mem : VariableAssignment) (k e : ℝ)
    (Ag : islossless A.guess) (Ac : islossless A.choose)
    (h : CPAHybrids A mem k e) :
    |Pr[ PKE.CPA(BasePKE,A).main () @ &mem : §res ] - 1/2| ≤ mlweGaps A mem + k + e := by
  rw [cpa_same (Adv := A)]
  exact (main_theorem mem Ag Ac).trans (add_le_add (add_le_add le_rfl h.1) h.2)

end

section
declare module A <: CORR_ADV {-Coins.kg, -Coins.enc, -CB.n1, -CB.n2}

theorem corr_bound (mem : VariableAssignment) (f k e : ℝ)
    (encode_noise : EncodeNoise) (good_decode : GoodDecode)
    (noise_commutes : NoiseCommutes) (cv_bound_valid : CVBoundValid)
    (cb : Pr[ CorrectnessBound.main () @ &mem : §res ] ≤ f)
    (Al : islossless A.find) (h : CorrHybrids A mem k e) :
    Pr[ PKE.Correctness_Adv(BasePKE,A).main () @ &mem : §res ] ≤ f + k + e := by
  rw [corr_same (A := A)]
  exact (correctness_theorem mem encode_noise good_decode noise_commutes cv_bound_valid Al).trans
    (add_le_add (add_le_add cb h.1) h.2)

end

-- EC: the final smt step. The two CPA terms occur in reverse order.
theorem combine {adv cpa₁ cpa₂ m₁ m₂ corr₁ corr₂ corr₃ ow f k e j entropy : ℝ}
    (q : ℤ) (hq : 0 ≤ q)
    (fo : adv ≤ 2 * cpa₁ + 2 * cpa₂ +
      ((2*q+3 : ℤ) : ℝ) * corr₁ + ((2*q+3 : ℤ) : ℝ) * corr₂ +
      ((2*q+3 : ℤ) : ℝ) * corr₃ + ow + j + 2 * ((2*q+2 : ℤ) : ℝ) * entropy)
    (c₁ : cpa₁ ≤ m₁ + k + e) (c₂ : cpa₂ ≤ m₂ + k + e)
    (r₁ : corr₁ ≤ f + k + e) (r₂ : corr₂ ≤ f + k + e)
    (r₃ : corr₃ ≤ f + k + e) (r₄ : ow ≤ f + k + e) :
    adv ≤ 2 * (m₂ + k + e) + 2 * (m₁ + k + e) +
      (3 * ((2*q+3 : ℤ) : ℝ) + 1) * (f + k + e) + j + 2 * ((2*q+2 : ℤ) : ℝ) * entropy := by
  have hn : (0 : ℝ) ≤ ((2*q+3 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ 2*q+3 by omega)
  refine fo.trans ?_
  linarith only [c₁, c₂, mul_le_mul_of_nonneg_left r₁ hn, mul_le_mul_of_nonneg_left r₂ hn,
    mul_le_mul_of_nonneg_left r₃ hn, r₄]

end Zswap.Security.Specification.MLWE_PKE_Hash
