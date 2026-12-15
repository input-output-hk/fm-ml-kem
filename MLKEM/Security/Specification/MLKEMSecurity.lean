import MLKEM.Security.Specification.Instantiation.Generators.MLWETrialSeparation
import MLKEM.Security.Specification.MLKEMSecurityPre
import MLKEM.Security.Specification.Instantiation.MLWEFresh

/-! MLKEMSecurity.ec, mlkem_spec_security. All games use the same
adversary, query budget and initial memory. The internal MLWE slots
are chosen fresh after fixing the adversary's footprint. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi
open scoped Classical

variable [Keccak]

section
variable [p : Models.Gaudi.Params]

theorem mlkem_spec_security (h : EtaVals) (t : MatrixTotal) : Secure source := by
  intro qHK small A RA ha hg hr hu ht count ll priv mem f hs prf prem
  obtain ⟨cb,b1,b2,b3,b4,b5,b6,b7⟩ := prem
  obtain ⟨slots,sep⟩ := fresh_slots hr.finite
  apply mlkem_spec_security_pre slots t qHK small mem f hs prf cb A RA count ll priv sep
  unfold Private at priv
  letI : Footprint.Restricted RA (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) :=
    ⟨hr.finite, by fp_disjoint⟩
  unfold Separated at sep
  haveI := FO_UU.ROWq_noise "MLKEM.FO" (parameters qHK) hPk A
  haveI := FO_UU.ROWq_declared (n := kvec) (R := AlgR) (seed := Seed)
    "MLKEM.FO" (parameters qHK) hPk A slots
  haveI := FO_UU.ROW_noise "MLKEM.FO" (parameters qHK) hPk A
  haveI := FO_UU.ROW_declared (n := kvec) (R := AlgR) (seed := Seed)
    "MLKEM.FO" (parameters qHK) hPk A slots
  haveI := FO_UU.RCorr_noise "MLKEM.FO" (parameters qHK) hPk A
  haveI := FO_UU.RCorr_declared (n := kvec) (R := AlgR) (seed := Seed)
    "MLKEM.FO" (parameters qHK) hPk A slots
  haveI := FO_UU.RCI_noise "MLKEM.FO" (parameters qHK) hPk A
  haveI := FO_UU.RCI_declared (n := kvec) (R := AlgR) (seed := Seed)
    "MLKEM.FO" (parameters qHK) hPk A slots
  haveI := FO_UU.RC_noise "MLKEM.FO" (parameters qHK) hPk A
  haveI := FO_UU.RC_declared (n := kvec) (R := AlgR) (seed := Seed)
    "MLKEM.FO" (parameters qHK) hPk A slots
  haveI := FO_UU.RIND_noise "MLKEM.FO" (parameters qHK) hPk A
  haveI := FO_UU.RIND_declared (n := kvec) (R := AlgR) (seed := Seed)
    "MLKEM.FO" (parameters qHK) hPk A slots
  haveI := FO_UU.ROWLq_noise "MLKEM.FO" (parameters qHK) hPk A
  haveI := FO_UU.ROWLq_declared (n := kvec) (R := AlgR) (seed := Seed)
    "MLKEM.FO" (parameters qHK) hPk A slots
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact corr_hybrids slots (FO_UU.ROWq "MLKEM.FO" (parameters qHK) hPk A) h mem hs prf b1
  · exact corr_hybrids slots (FO_UU.ROW "MLKEM.FO" (parameters qHK) hPk A) h mem hs prf b2
  · exact corr_hybrids slots (FO_UU.RCorr "MLKEM.FO" (parameters qHK) hPk A) h mem hs prf b3
  · exact corr_hybrids slots (FO_UU.RCI "MLKEM.FO" (parameters qHK) hPk A) h mem hs prf b4
  · exact corr_hybrids slots (FO_UU.RC "MLKEM.FO" (parameters qHK) hPk A) h mem hs prf b5
  · exact cpa_hybrids slots (FO_UU.RIND "MLKEM.FO" (parameters qHK) hPk A) h mem hs prf b6
  · exact cpa_hybrids slots (FO_UU.ROWLq "MLKEM.FO" (parameters qHK) hPk A) h mem hs prf b7

end

/-- Security768.ec, mlkem768_secure. -/
theorem mlkem768_secure (t : @MatrixTotal params768 _) :
    @Secure params768 _ (@source params768 _) :=
  @mlkem_spec_security _ params768 eta_vals768 t

/-- Security1024.ec, mlkem1024_secure. -/
theorem mlkem1024_secure (t : @MatrixTotal params1024 _) :
    @Secure params1024 _ (@source params1024 _) :=
  @mlkem_spec_security _ params1024 eta_vals1024 t

end MLKEM.Security.Specification.Formosa
