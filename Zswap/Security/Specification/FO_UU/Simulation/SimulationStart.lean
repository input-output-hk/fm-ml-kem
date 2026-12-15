import Zswap.Security.Specification.FO_UU.Simulation.SimulationGames
import Zswap.Security.Specification.FO_UU.Oracles.EagerBound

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
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt}

variable [Countable ciphertext]

-- Compare three adversary callbacks and the fresh encapsulation.
set_option maxHeartbeats 1300000 in
theorem Gm1_main2 (mem : VariableAssignment) :
    Pr[ Gm1(RO_x2E,A).main () @ &mem : §res ] =
    Pr[ Gm2(H1,UU1RF,A).main2 () @ &mem : §res ] := by
  -- EC: proc; inline {1} 2; sp; wp.
  byequiv
  equiv_proc; stmt_inline{1} 1; stmt_wp
  equiv_call (_ : ={J.RF.m, FunRO.f, RO2.RO.m, KEMROMx2.CCA.cstar, KEMROMx2.CCA.sk})
  · equiv_proc; stmt_sp; stmt_if
    · ec_auto
    · stmt_inline{1} 0; stmt_inline{2} 0; stmt_sp
      equiv_seq 1 1 : (={glob A} ∧ ={J.RF.m, FunRO.f, RO2.RO.m, KEMROMx2.CCA.cstar,
        KEMROMx2.CCA.sk, c0, m'})
      · stmt_inline*; ec_auto; ec_progress
      stmt_if
      · ec_auto
      · stmt_inline*; stmt_sp; stmt_if <;> ec_auto
      · stmt_inline*; ec_auto; ec_prep
    · ec_auto; ec_prep
  · equiv_proc; ec_auto; ec_prep
  · equiv_proc; ec_auto; ec_prep
  -- EC: by conseq />;[by smt() | by sim].
  stmt_wp
  equiv_call (_ : ={glob A} ∧ ={J.RF.m, FunRO.f, RO2.RO.m, KEMROMx2.CCA.cstar,
    KEMROMx2.CCA.sk})
  · equiv_proc; stmt_inline*; ec_auto; ec_prep
  stmt_inline*; equiv_rnd; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp
  equiv_while (={l,m} ∧ ={glob A} ∧ ={J.RF.m})
  · ec_auto; ec_prep
  ec_auto; ec_progress

end
end Zswap.Security.Specification.FO_UU
