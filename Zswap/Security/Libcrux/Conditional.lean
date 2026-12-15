import Zswap.Security.Libcrux.Refinement.FromSpec
import Zswap.Security.Specification.MLKEMSecurity

/-! IND-CCA bounds for portable libcrux in the shared random oracle model.
Hash agreement and termination are explicit hypotheses. -/

namespace Zswap.Security.Libcrux
open Specification
open Models.Gaudi Equivalence.Statements Formosa
variable [Keccak]

/-- Transfer the ML-KEM-768 specification bound to the portable Rust game. -/
theorem libcrux768_secure (h : HashAgreement) (t : @MatrixTotal params768 _) :
    @Secure params768 _ (@rust params768 _ h t) :=
  libcrux768_of_spec h t (mlkem768_secure t)

/-- Transfer the ML-KEM-1024 specification bound to the portable Rust game. -/
theorem libcrux1024_secure (h : HashAgreement) (t : @MatrixTotal params1024 _) :
    @Secure params1024 _ (@rust params1024 _ h t) :=
  libcrux1024_of_spec h t (mlkem1024_secure t)

end Zswap.Security.Libcrux
