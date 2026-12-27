import MLKEM.Security.Specification.Instantiation.MLWEThresholds
import MLKEM.Security.Specification.MLWE.MLWEConclusion

/-! Specialize the generic CCA reduction to ML-KEM. This intermediate
bound is for FO_K and still uses the algebraic MLWE and PRG games. -/

namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi
open scoped Classical

variable [p : Models.Gaudi.Params] [Keccak]

noncomputable def algebraicFailure (mem : VariableAssignment) : ℝ :=
  Pr[ (MLWE_PKE_Hash.CorrectnessBound.main mlwe noiseParams) () @ &mem : §res ]

def Separated (slots : String) (RA : Finset VariableName) : Prop :=
  RestrictedRegion RA (
    {Lens.globalVarName (@MLWE_PKE_Hash.Coins.kg kvec AlgR Seed _ _ slots)} ∪
    {Lens.globalVarName (@MLWE_PKE_Hash.Coins.enc kvec AlgR _ slots)} ∪
    {Lens.globalVarName (@MLWE_PKE_Hash.CB.n1 AlgR _ slots)} ∪
    {Lens.globalVarName (@MLWE_PKE_Hash.CB.n2 AlgR _ slots)})

theorem algebraic_cca (slots : String) (qHK : ℕ) (small : 2 * (qHK : ℤ) + 2 < (2 : ℤ)^256 - 1)
    (mem : VariableAssignment) (f k e : ℝ) (cb : algebraicFailure mem ≤ f) :
    FO_UU.Applies "MLKEM.FO" (parameters qHK) hPk qHK fun A RA B =>
      Separated slots RA → MLWE_PKE_Hash.Hybrids slots mlwe B mem k e →
      FO_UU.ccaAdvantage "MLKEM.FO" (parameters qHK) hPk A mem ≤
        2 * (MLWE_PKE_Hash.mlweGaps mlwe B.rowlq mem + k + e) +
        2 * (MLWE_PKE_Hash.mlweGaps mlwe B.rind mem + k + e) +
        (3 * (2*(qHK : ℝ) + 3) + 1) * (f + k + e) + B.rejection mem +
        2 * (2*(qHK : ℝ) + 2) * (1 / (2 : ℝ)^256) := by
  have hc : (parameters qHK).qHC < (Fintype.card Seed : ℤ) - 1 := by
    rw [card_seed, Nat.cast_pow, Nat.cast_ofNat]; exact small
  have h := MLWE_PKE_Hash.conclusion slots mlwe (parameters qHK) noiseParams hPk "MLKEM.FO" mem qHK
    f k e encode_noise good_decode noise_commutes cv_bound_valid cb rfl rfl
    (by change 2*(qHK : ℤ)+1 = qHK+(qHK : ℤ)+1; omega) rfl rfl
    (by change 2*(qHK : ℤ)+1+1 = 2*(qHK : ℤ)+2; omega) hc
  rw [transform_eq] at h
  simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, eps_seed] at h
  exact h

end MLKEM.Security.Specification.Formosa
