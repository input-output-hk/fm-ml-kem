import Zswap.Security.Specification.FO_UU.Online.OnlineGame
import Zswap.Security.Specification.FO_UU.Online.OnlineGuess
import Zswap.Security.Specification.FO_UU.Oracles.EagerBound
import GaudisCrypt.Logic.ECEcallEquiv

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf}

variable [Countable ciphertext]

-- EC: proc;inline *;wp. Couple the initialization and both calls to find.
set_option maxHeartbeats 600000 in
theorem owmod (mem : VariableAssignment) :
    Pr[ T.PKEROM.OW_PCVA(FunRO,T.TT,BUUOW).main () @ &mem : §res ] =
    Pr[ T.PKEROM.OW_PCVA(FunRO,T.TT,BUUOWMod).main () @ &mem : §res ] := by
  byequiv
  equiv_proc
  equiv_seq 5 5 : (={FunRO.f,T.PKEROM.OW_PCVA.cc,T.PKEROM.OW_PCVA.sk,m'})
  · stmt_inline*; stmt_wp
    equiv_ecall (owmod_guess §pk1{1})
    stmt_wp; equiv_rnd; equiv_rnd; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp
    equiv_while (={l,m0} ∧ ={glob A})
    · ec_auto; ec_progress
    ec_auto; intros
    constructor
    · grind
    intros
    constructor
    · grind [counted_empty]
    ec_progress
  stmt_inline*; ec_auto; ec_progress

end
end Zswap.Security.Specification.FO_UU
