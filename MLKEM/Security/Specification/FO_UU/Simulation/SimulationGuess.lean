import MLKEM.Security.Specification.FO_UU.Simulation.SimulationStart
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationHash
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationDecrypt
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound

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

-- Three callbacks on each side carry the cache relation and failure flag.
set_option maxHeartbeats 3200000 in
theorem G1_G2_guess
    (A_ll : CCAx2Lossless(A, RA)) :
    equiv[ A(H1,KEMROMx2.CCA.O(H1,UU1RF)).guess (pk,c,k) ~
      A(H2(FunRO),KEMROMx2.CCA.O(H2(FunRO),UU2)).guess (pk,c,k) :
      ={H1.bad} ∧ (¬ §H1.bad{2} → ={arg} ∧ ={glob A} ∧ ={FunRO.f, KEMROMx2.CCA.cstar, KEMROMx2.CCA.sk, H1.bad} ∧
      consistent (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2} §J.RF.m{1} §RO2.RO.m{1}
        §RO2.RO.m{2} §UU2.lD{2}) ==>
      ={H1.bad} ∧ (¬ §H1.bad{2} → ={res}) ] := by
  -- EC: call(:H1.bad, ... , ={H1.bad}).
  equiv_proc_to_stmt
  equiv_call (_ : §H1.bad, ={glob A} ∧ ={FunRO.f, KEMROMx2.CCA.cstar, KEMROMx2.CCA.sk, H1.bad} ∧
      consistent (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2} §J.RF.m{1} §RO2.RO.m{1}
        §RO2.RO.m{2} §UU2.lD{2}, ={H1.bad})
  case ll => exact A_ll
  case pre => equiv_auto; ec_progress; grind only
  case oracle =>
    equiv_proc; stmt_sp; stmt_if
    · ec_progress
    · equiv_call G1_G2_dec; ec_globs; equiv_auto; ec_progress
    · equiv_auto; ec_progress
  case oracle =>
    equiv_proc; equiv_auto; ec_progress
  case oracle =>
    simp only [KEM_ROM_x2.POracle_x2.get2.mk_simp]
    equiv_conseq_frame G1_G2_get
  all_goals try (solve | islossless)
  all_goals try (solve | phoare_proc; stmt_inline*; islossless)
  all_goals try (solve | phoare_conseq (by islossless) (by
    hoare_proc; stmt_inline*; hoare_auto))
  upto_left_oracles
  all_goals hoare_proc; stmt_inline*; hoare_auto <;> intros <;> grind

end
end MLKEM.Security.Specification.FO_UU
