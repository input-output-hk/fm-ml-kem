import MLKEM.Security.Specification.FO_UU.Simulation.SimulationStart
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationHash
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationDecrypt
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound
import MLKEM.Security.Specification.FO_UU.IndependentKey.ChallengeTables

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt} with glob RA

variable [Countable ciphertext]

-- When the challenge fails to decrypt, no query can set the inversion flag.
set_option maxHeartbeats 1500000 in
theorem G2_G3_failure
    (A_ll : CCAx2Lossless(A, RA)) :
    equiv[ A(H2(FunRO),KEMROMx2.CCA.O(H2(FunRO),UU2)).guess (pk,c,k) ~
      A(H2(FunRO),KEMROMx2.CCA.O(H2(FunRO),UU2)).guess (pk,c,k) :
      ={H1.bad,H2.invert,H2.mtgt,KEMROMx2.CCA.cstar,KEMROMx2.CCA.sk} ∧
      §H1.bad{1} ∧ §KEMROMx2.CCA.cstar{2} ≠ none ∧
      some §H2.mtgt{2} ≠ dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) ==>
      ={H2.invert,H1.bad} ∧ §H1.bad{1} ] := by
  -- EC: rnd;wp;call(:H1.bad,false,CCA.cstar{2} <> None /\ ...).
  equiv_proc_to_stmt
  equiv_call (_ : §H1.bad, ={glob A} ∧ False, ={H1.bad,H2.invert,H2.mtgt,KEMROMx2.CCA.cstar,KEMROMx2.CCA.sk} ∧
      §H1.bad{1} ∧ §KEMROMx2.CCA.cstar{2} ≠ none ∧
      some §H2.mtgt{2} ≠ dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}))
  case ll => exact A_ll
  case pre => equiv_auto; ec_progress
  case oracle =>
    equiv_proc; stmt_sp; stmt_if
    · ec_progress
    · stmt_inline*; stmt_sp; stmt_if
      · ec_progress
      all_goals equiv_auto
    · equiv_auto
  all_goals try (solve | equiv_proc; equiv_auto <;> ec_progress)
  -- EC: + by move => *;auto => />;islossless.
  all_goals try (solve | islossless)
  all_goals try (solve | phoare_conseq (by islossless) (by
    hoare_proc; stmt_inline*; hoare_auto <;> ec_progress))
  all_goals try (solve | ec_progress)
  -- EC: + by move => *;proc;inline*;auto => />;smt(dkey_ll).
  upto_left_oracles
  all_goals hoare_proc; stmt_inline*; hoare_auto <;> ec_progress

end
end MLKEM.Security.Specification.FO_UU
