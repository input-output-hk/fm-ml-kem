import MLKEM.Security.Libcrux.Concrete

/-! Transfer the correctness bound in the shared random oracle model
to the extracted portable implementation. -/

namespace MLKEM.Security.Libcrux
open GaudisCrypt GaudisCrypt.EC Specification Models.Gaudi Equivalence.Statements Formosa
section
variable [Params] [Keccak]

theorem correctness_transfer (h : HashAgreement) (t : MatrixTotal) (mem : VariableAssignment) :
    correctnessFailure (rust h t) mem = correctnessFailure source mem := by
  rw [rust_eq]

end

namespace Concrete
open Specification.Concrete (matrixTotal)
attribute [local instance] FIPS202.keccak

section
attribute [local instance] params768

theorem libcrux768_correctness (mem : VariableAssignment) (f hs prf : ℝ)
    (cb : failure mem ≤ f) (b : correctnessPremises mem hs prf) :
    correctnessFailure (rust Equivalence.Libcrux.SHA3.hashAgreement matrixTotal) mem ≤ f + hs + 2 * prf := by
  rw [correctness_transfer]
  exact Specification.Concrete.mlkem768_correctness mem f hs prf cb b

end

section
attribute [local instance] params1024

theorem libcrux1024_correctness (mem : VariableAssignment) (f hs prf : ℝ)
    (cb : failure mem ≤ f) (b : correctnessPremises mem hs prf) :
    correctnessFailure (rust Equivalence.Libcrux.SHA3.hashAgreement matrixTotal) mem ≤ f + hs + 2 * prf := by
  rw [correctness_transfer]
  exact Specification.Concrete.mlkem1024_correctness mem f hs prf cb b

end

end Concrete
end MLKEM.Security.Libcrux
