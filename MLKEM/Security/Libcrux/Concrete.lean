import MLKEM.Equivalence.Libcrux.Keccak.KeccakSponge
import MLKEM.Security.Specification.Concrete
import MLKEM.Security.Libcrux.Conditional

/-! Instantiate the portable libcrux bounds with the hash agreement and
matrix termination proofs. The games retain the shared random oracle. -/

namespace MLKEM.Security.Libcrux.Concrete
open Models.Gaudi Specification.Formosa
open Specification.Concrete (matrixTotal)
attribute [local instance] FIPS202.keccak

theorem libcrux768_secure :
    @Secure params768 _ (@rust params768 _ Equivalence.Libcrux.SHA3.hashAgreement (@matrixTotal params768)) :=
  MLKEM.Security.Libcrux.libcrux768_secure Equivalence.Libcrux.SHA3.hashAgreement (@matrixTotal params768)

theorem libcrux1024_secure :
    @Secure params1024 _ (@rust params1024 _ Equivalence.Libcrux.SHA3.hashAgreement (@matrixTotal params1024)) :=
  MLKEM.Security.Libcrux.libcrux1024_secure Equivalence.Libcrux.SHA3.hashAgreement (@matrixTotal params1024)

end MLKEM.Security.Libcrux.Concrete
