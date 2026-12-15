import MLKEM.Models.Gaudi.KeccakPermutation
import MLKEM.Models.Gaudi.KeccakPadding
import MLKEM.Security.Specification.Termination
import MLKEM.Security.Specification.MLKEMCorrectness

/-! Matrix termination, correctness and IND-CCA bounds for the executable
FIPS 202 specification. The message and public-key digest query still uses
the shared random oracle. -/

namespace MLKEM.Security.Specification.Concrete
open GaudisCrypt Models.Gaudi Formosa
attribute [local instance] FIPS202.keccak

theorem shakeFacts : Sampling.ShakeFacts where
  perm := FIPS202.keccakF_injective
  padding := by
    intro input h s hs
    change FIPS202.keccakF s = FIPS202.absorb 168 0x1f input at hs
    have e : Sampling.block s = FIPS202.output 168 (FIPS202.absorb 168 0x1f input) :=
      congrArg (FIPS202.output 168) hs
    rw [e]
    exact ⟨FIPS202.padding h (by decide) (by decide),
      FIPS202.padding h (by decide) (by decide), FIPS202.padding h (by decide) (by decide)⟩

theorem kyber_terminates (rho : Seed) (i j : Nat) :
    ∃ a, Models.Functional.sampleNTT rho i j = some a :=
  Sampling.kyber_terminates shakeFacts rho i j

/-- Both matrix orientations, for every parameter set including 512. -/
theorem matrixTotal [Params] : MatrixTotal := Sampling.matrixTotal shakeFacts

theorem mlkem768_secure : @Secure params768 _ (@source params768 _) :=
  Formosa.mlkem768_secure (@matrixTotal params768)

theorem mlkem1024_secure : @Secure params1024 _ (@source params1024 _) :=
  Formosa.mlkem1024_secure (@matrixTotal params1024)

section
attribute [local instance] params768

theorem mlkem768_correctness (mem : VariableAssignment) (f hs prf : ℝ)
    (cb : failure mem ≤ f) (b : correctnessPremises mem hs prf) :
    correctnessFailure source mem ≤ f + hs + 2 * prf :=
  mlkem_spec_correctness eta_vals768 matrixTotal mem f hs prf cb b

end

section
attribute [local instance] params1024

theorem mlkem1024_correctness (mem : VariableAssignment) (f hs prf : ℝ)
    (cb : failure mem ≤ f) (b : correctnessPremises mem hs prf) :
    correctnessFailure source mem ≤ f + hs + 2 * prf :=
  mlkem_spec_correctness eta_vals1024 matrixTotal mem f hs prf cb b

end

end MLKEM.Security.Specification.Concrete
