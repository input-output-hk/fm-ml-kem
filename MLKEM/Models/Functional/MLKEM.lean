import MLKEM.Models.Functional.Sampling
import FIPS203.MLKEM

/-! Compatibility names for the existing proofs. The definitions live in FIPS203. -/

namespace MLKEM.Models.Functional
export FIPS203 (
  validatePublicKey validatePrivateKey keygen encapsulate decapsulate)

namespace KPKE
export FIPS203.KPKE (
  decrypt keygen encrypt)
end KPKE

end MLKEM.Models.Functional
