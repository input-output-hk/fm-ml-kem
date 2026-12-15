import Zswap.Security.Specification.Statements
import Zswap.Security.Libcrux.Refinement.Operations

/-! Stage two. This implication uses the source theorem as a hypothesis.
../Conditional.lean supplies the two proved instances. The adversary and the entire RHS stay unchanged. -/

namespace Zswap.Security.Libcrux
open Specification
open Models.Gaudi Equivalence.Statements Formosa
variable [Keccak]

theorem transfer_secure [p : Params] (h : HashAgreement) (t : MatrixTotal)
    (src : Secure source) : Secure (rust h t) := by
  rw [rust_eq]
  exact src

theorem libcrux768_of_spec (h : HashAgreement) (t : @MatrixTotal params768 _)
    (src : @Secure params768 _ (@source params768 _)) :
    @Secure params768 _ (@rust params768 _ h t) :=
  transfer_secure (p := params768) h t src

theorem libcrux1024_of_spec (h : HashAgreement) (t : @MatrixTotal params1024 _)
    (src : @Secure params1024 _ (@source params1024 _)) :
    @Secure params1024 _ (@rust params1024 _ h t) :=
  transfer_secure (p := params1024) h t src

end Zswap.Security.Libcrux
