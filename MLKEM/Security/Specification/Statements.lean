import MLKEM.Security.Specification.Experiments.Reductions
import MLKEM.Security.Specification.Experiments.Generators

/-! Security768.ec and Security1024.ec. The games, reductions, premises
and bound are independent of the Rust extraction. -/

namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Models.Gaudi
open scoped Classical

variable [p : Models.Gaudi.Params] [Keccak]

/-- FO_MLKEM instantiated with MLWE_PKE_HASH_PRG and J. Eliminate
the six query-count equalities by construction. qD is unused. -/
noncomputable def parameters (qHK : ℕ) :
    FO_UU.Params (plaintext := Seed) (randomness := Seed) (pkey := PublicKey)
      (skey := PKVec) (ciphertext := Ciphertext) (key := Seed) (K := Seed) where
  dplaintext := srand
  dplaintext_fu := srand_fu
  dplaintext_ll := srand_ll
  dplaintext_uni := srand_uni
  randd := srand
  randd_ll := srand_ll
  kg := srand >>= fun d => pure (Formosa.kg (prgKG d))
  kg_ll := by
    rw [is_lossless_iff_expected, SubProbability.expected_bind]
    simp only [expected_pure]
    exact (is_lossless_iff_expected _).mp srand_ll
  enc r pk m := encrypt pk m (prgEnc r)
  dec sk c := some (decrypt sk c)
  qH := 2 * (qHK : ℤ) + 1
  ge0_qH := by omega
  qV := 0
  ge0_qV := by omega
  qP := 0
  ge0_qP := by omega
  qHC := 2 * (qHK : ℤ) + 2
  ge0_qHC := by omega
  dkey := srand
  dkey_ll := srand_ll
  dkey_uni := srand_uni
  dkey_fu := srand_fu
  dK := srand
  dK_ll := srand_ll
  F := rejectKey
  qHT := qHK
  ge0_qHT := by omega
  qHU := qHK
  ge0_qHU := by omega
  qD := 0
  ge0_qD := by omega

abbrev Concrete := Reductions PublicKey PKVec Seed Ciphertext

/-- Security768.ec and Security1024.ec lines 54–112, grouping k_i and e_i. -/
def Premises (R : Concrete) (mem : VariableAssignment) (failprob hsadv prfadv : ℝ) : Prop :=
  failure mem ≤ failprob ∧
  generatorBounds (DC(R.rowq)) mem hsadv prfadv ∧
  generatorBounds (DC(R.row)) mem hsadv prfadv ∧
  generatorBounds (DC(R.rcorr)) mem hsadv prfadv ∧
  generatorBounds (DC(R.rci)) mem hsadv prfadv ∧
  generatorBounds (DC(R.rc)) mem hsadv prfadv ∧
  generatorBounds (D(R.rind)) mem hsadv prfadv ∧
  generatorBounds (D(R.rowlq)) mem hsadv prfadv

/-- The final term uses Security.Specification.eps_seed. -/
noncomputable def bound (qHK : ℕ) (R : Concrete) (mem : VariableAssignment)
    (failprob hsadv prfadv : ℝ) : ℝ :=
  2 * (mlweGaps R.rowlq mem + hsadv + 2 * prfadv) +
  2 * (mlweGaps R.rind mem + hsadv + 2 * prfadv) +
  (3 * (2 * (qHK : ℝ) + 3) + 1) * (failprob + hsadv + 2 * prfadv) +
  R.rejection mem +
  2 * (2 * (qHK : ℝ) + 2) * (1 / (2 : ℝ)^256)

/-- State private to the specification game and the two noise oracles.
DC, D and CorrectnessBound use locals for their temporary values. -/
def Private (RA : Finset VariableName) : Prop :=
  RestrictedRegion RA ({Lens.globalVarName Games.RO.RO.m} ∪ {Lens.globalVarName Games.Model.CCA.sk} ∪
    {Lens.globalVarName Games.Model.CCA.cstar} ∪ {Lens.globalVarName Noise.PRF.k} ∪ {Lens.globalVarName Noise.RF.m})

/-- IND-CCA in the ROM. Applies quantifies over the adversary and its
state and includes the count and losslessness obligations. The adversary,
memory and query budget are shared by all terms of the bound. -/
def Secure (impl : Operations) : Prop :=
  ∀ qHK : ℕ, 2 * (qHK : ℤ) + 2 < (2 : ℤ)^256 - 1 →
    FO_UU.Applies "MLKEM.FO" (parameters qHK) hPk qHK fun A RA R =>
      Private RA → ∀ (mem : VariableAssignment) (failprob hsadv prfadv : ℝ),
        Premises R mem failprob hsadv prfadv →
          Games.advantage impl A mem ≤ bound qHK R mem failprob hsadv prfadv

end MLKEM.Security.Specification.Formosa
