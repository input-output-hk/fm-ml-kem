import MLKEM.Security.Specification.Instantiation.Premises.SplitEncryption
import MLKEM.Security.Specification.MLKEMSecurity

/-! Security768.ec and Security1024.ec, k1–k7 and e1–e7.
Choose private coin slots after binding the adversary, as in MLWEFresh. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa.Split
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi
open scoped Classical

variable [p : Models.Gaudi.Params] [Keccak]

def premises (slots : String) (R : Formosa.Concrete) (mem : VariableAssignment)
    (f hs prf : ℝ) : Prop :=
  failure mem ≤ f ∧
  bounds (DC_KG(slots,R.rowq)) (DC_ENC(slots,R.rowq)) mem hs prf ∧
  bounds (DC_KG(slots,R.row)) (DC_ENC(slots,R.row)) mem hs prf ∧
  bounds (DC_KG(slots,R.rcorr)) (DC_ENC(slots,R.rcorr)) mem hs prf ∧
  bounds (DC_KG(slots,R.rci)) (DC_ENC(slots,R.rci)) mem hs prf ∧
  bounds (DC_KG(slots,R.rc)) (DC_ENC(slots,R.rc)) mem hs prf ∧
  bounds (D_KG(slots,R.rind)) (D_ENC(slots,R.rind)) mem hs prf ∧
  bounds (D_KG(slots,R.rowlq)) (D_ENC(slots,R.rowlq)) mem hs prf

open scoped TrialSeparation

theorem premises_iff (qHK : ℕ) :
    FO_UU.Applies "MLKEM.FO" (parameters qHK) hPk qHK fun _ RA R =>
      Private RA → ∀ (slots : String), Separated slots RA →
        ∀ mem f hs prf, premises slots R mem f hs prf ↔ Premises R mem f hs prf := by
  intro A RA state _ _ priv slots sep mem f hs prf
  unfold Private at priv
  obtain ⟨ha, hu, ht⟩ := state.declarations
  haveI := state.excludes priv
  unfold Separated at sep
  haveI := state.excludes sep
  unfold premises Premises
  exact and_congr Iff.rfl (and_congr (corr_iff slots _ mem hs prf)
    (and_congr (corr_iff slots _ mem hs prf) (and_congr (corr_iff slots _ mem hs prf)
      (and_congr (corr_iff slots _ mem hs prf) (and_congr (corr_iff slots _ mem hs prf)
        (and_congr (cpa_iff slots _ mem hs prf) (cpa_iff slots _ mem hs prf)))))))

end MLKEM.Security.Specification.Formosa.Split
