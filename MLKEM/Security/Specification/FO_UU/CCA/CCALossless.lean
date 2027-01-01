import MLKEM.Security.Specification.FO_UU.CCA.CCACorrectnessCount
import MLKEM.Security.Specification.FO_UU.CCA.CCARecoveryCount
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

section
variable (A : KEMROMx2.CCA_ADV) [Module.Declared A countState]
variable (Z : Module.Varset) [Module.Declared Z countState]

variable [Countable ciphertext]

declare module H <: T.Hash {-A,-Z}
declare module V <: T.PKEROM.VA_ORC {-A,-Z}

set_option maxHeartbeats 900000

-- EC: by move => *;proc;inline *; call(:true);islossless.
-- The encapsulation calls the first hash through two aliases.
theorem BUUC_ll (h : islossless H.get)
    (A_ll : CCAx2Lossless(A, Z)) :
    islossless BUUC(H).find := by
  islossless
  all_goals try assumption
  apply A_ll((_), (_))
  all_goals first | (islossless <;> assumption) | assumption

theorem BUUCI_ll (h : islossless H.get)
    (A_ll : CCAx2Lossless(A, Z)) :
    islossless BUUCI(H).find := by
  islossless
  all_goals try assumption
  apply A_ll((_), (_))
  all_goals first | (islossless <;> assumption) | assumption

theorem BUUOWMod_ll (h : islossless H.get)
    (A_ll : CCAx2Lossless(A, Z)) :
    islossless BUUOWMod(H,V).find := by
  islossless
  apply A_ll((_), (_))
  all_goals first | (islossless <;> assumption) | assumption

end
end MLKEM.Security.Specification.FO_UU
