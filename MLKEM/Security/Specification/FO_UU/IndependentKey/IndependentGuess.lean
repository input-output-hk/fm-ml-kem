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

-- Three callbacks on each side preserve the tables away from the challenge.
set_option maxHeartbeats 3200000 in
theorem G2_G3_guess
    (A_ll : CCAx2Lossless(A, RA)) :
    equiv[ A(H2(FunRO),KEMROMx2.CCA.O(H2(FunRO),UU2)).guess (pk,c,k) ~
      A(H2(FunRO),KEMROMx2.CCA.O(H2(FunRO),UU2)).guess (pk,c,k) :
      ={H2.invert} ∧ (¬ §H2.invert{2} → ={arg} ∧ ={glob A} ∧ ={FunRO.f, KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr} ∧
      §KEMROMx2.CCA.cstar{2} ≠ none ∧
      some §H2.mtgt{2} = dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) ∧
      offTarget §KEMROMx2.CCA.cstar{2} §H2.mtgt{2} §UU2.lD{1} §UU2.lD{2} §RO2.RO.m{1} §RO2.RO.m{2}) ==>
      ={H2.invert} ∧ (¬ §H2.invert{2} → ={res,H1.bad}) ] := by
  -- EC: rnd;wp;call(: H2.invert, ... , ={H2.invert}).
  equiv_proc_to_stmt
  equiv_call (_ : §H2.invert, ={glob A} ∧ ={FunRO.f, KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr} ∧
      §KEMROMx2.CCA.cstar{2} ≠ none ∧
      some §H2.mtgt{2} = dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) ∧
      offTarget §KEMROMx2.CCA.cstar{2} §H2.mtgt{2} §UU2.lD{1} §UU2.lD{2} §RO2.RO.m{1} §RO2.RO.m{2}, ={H2.invert})
  case ll => exact A_ll
  case pre => equiv_auto; ec_progress; grind only
  -- EC: proc;sp;if;1:by auto. inline {1} 1;inline {2} 1.
  case oracle =>
    equiv_proc; stmt_sp; stmt_if
    · ec_progress
    · stmt_inline*; stmt_sp; stmt_if
      · ec_prep; grind [offTarget]
      · equiv_auto; intros; grind [offTarget]
      · equiv_auto; intros; grind [offTarget, assoc_cons]
    · equiv_auto; ec_progress
  case oracle =>
    equiv_proc; equiv_auto; ec_progress
  case oracle =>
    simp only [KEM_ROM_x2.POracle_x2.get2.mk_simp]
    equiv_conseq_frame G2_G3_get
  all_goals try (solve | islossless)
  all_goals try (solve | phoare_conseq (by islossless) (by
    hoare_proc; stmt_inline*; hoare_auto))
  upto_left_oracles
  all_goals hoare_proc; stmt_inline*; hoare_auto

end
end MLKEM.Security.Specification.FO_UU
