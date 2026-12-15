import Zswap.Equivalence.Audit
import Zswap.Security.Specification.Audit
import Zswap.Security.Libcrux.Audit

/-! The pure ML-KEM specification, Gaudi and Rust models, and refinement proofs. Supply a Keccak instance to use the Gaudi modules. -/

namespace Zswap.Models.Gaudi

noncomputable abbrev MLKEM512 [Keccak] := @MLKEM params512 _
noncomputable abbrev MLKEM768 [Keccak] := @MLKEM params768 _
noncomputable abbrev MLKEM1024 [Keccak] := @MLKEM params1024 _

end Zswap.Models.Gaudi
