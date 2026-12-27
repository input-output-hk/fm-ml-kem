import MLKEM.Security.Specification.FO_UU.Oracles.RejectionGames

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m}

theorem realRO_eq : RealRO = KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO) := rfl

theorem Gm1_RF (mem : VariableAssignment) :
    Pr[ Gm1(RealRO,A).main () @ &mem : §res ] =
    Pr[ J.IND(J.RF,D).main () @ &mem : §res ] := by
  -- EC: proc;inline {2} 2;inline {2} 1;inline {1} 2; inline {1} 1.
  byequiv
  equiv_proc
  stmt_inline{2} 1; stmt_inline{1} 1
  equiv_sim
  stmt_inline*; equiv_auto; ec_prep

variable [Countable ciphertext]

-- Couple all three oracle procedures of the CCA adversary.
set_option maxHeartbeats 2300000 in
theorem Gm0_PRF (mem : VariableAssignment) :
    Pr[ KEMROMx2.CCA(RealRO,UU,A).main () @ &mem : §res ] =
    Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] := by
  -- EC: proc;inline {2} 2;inline {2} 1; inline {1} 3.
  byequiv
  equiv_proc
  stmt_inline{2} 1; stmt_inline{2} 0; stmt_inline{1} 1
  -- EC: swap {1} 4 -3.  Only the two independent samples need reordering.
  stmt_swap{1} 4 -1
  stmt_wp
  equiv_call (_ : ={RO1.RO.m, RO2.RO.m, KEMROMx2.CCA.cstar} ∧
    (§KEMROMx2.CCA.sk{1}).1 = (§KEMROMx2.CCA.sk{2}).1 ∧
    (§KEMROMx2.CCA.sk{1}).2 = §J.PRF.k{2})
  · equiv_proc; stmt_sp; stmt_if
    · ec_progress
    · -- EC: inline {1} 1;inline {2} 1. ... seq 4 4 : (... /\ ={m'}).
      stmt_inline{1} 0; stmt_inline{2} 0; stmt_sp
      equiv_seq 1 1 : (={RO1.RO.m, RO2.RO.m, KEMROMx2.CCA.cstar} ∧
        (§KEMROMx2.CCA.sk{1}).1 = (§KEMROMx2.CCA.sk{2}).1 ∧
        (§KEMROMx2.CCA.sk{1}).2 = §J.PRF.k{2} ∧
        (§sk{1}).2 = §J.PRF.k{2} ∧ ={c0,m'})
      · stmt_inline*; stmt_sp; stmt_if
        · ec_progress
        all_goals equiv_auto
        all_goals ec_prep
        all_goals grind
      stmt_if
      · ec_progress
      · stmt_inline*; equiv_auto; ec_progress
      · stmt_inline*; equiv_auto; ec_progress
    · equiv_auto; ec_progress
  · equiv_proc; equiv_auto; ec_progress
  · equiv_proc; equiv_auto; ec_progress
  stmt_wp
  equiv_call (_ : ={glob A} ∧ ={RO1.RO.m, RO2.RO.m, KEMROMx2.CCA.cstar} ∧
    (§KEMROMx2.CCA.sk{1}).1 = (§KEMROMx2.CCA.sk{2}).1 ∧
    (§KEMROMx2.CCA.sk{1}).2 = §J.PRF.k{2})
  · -- EC: by inline *;conseq/>;sim. Separate the two map updates to frame A.
    equiv_proc
    equiv_seq 2 2 : (={glob A} ∧ ={RO1.RO.m, RO2.RO.m, KEMROMx2.CCA.cstar} ∧
      (§KEMROMx2.CCA.sk{1}).1 = (§KEMROMx2.CCA.sk{2}).1 ∧
      (§KEMROMx2.CCA.sk{1}).2 = §J.PRF.k{2} ∧ ={c,m})
    · stmt_inline*; equiv_auto; ec_progress
    stmt_inline*; equiv_auto; ec_progress
  stmt_inline*; equiv_auto; ec_progress

/-- FO_UU.ec 682–734. Exact signed difference for replacing the keyed
rejection function with a lazy random function. -/
theorem Gm0_Gm1 (mem : VariableAssignment) :
    Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] -
      Pr[ Gm1(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),A).main () @ &mem : §res ] =
    Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] -
      Pr[ J.IND(J.RF,D).main () @ &mem : §res ] := by
  rw [← realRO_eq]
  exact congrArg₂ (· - ·) (Gm0_PRF mem) (Gm1_RF mem)

end
end MLKEM.Security.Specification.FO_UU
