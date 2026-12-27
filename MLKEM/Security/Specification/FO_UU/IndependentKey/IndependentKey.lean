import MLKEM.Security.Specification.FO_UU.IndependentKey.IndependentGame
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
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt}

variable [Countable ciphertext]

-- EC: proc. swap {1} [9..10] 8. swap {1} 9 7. swap {2} 9 7. swap {2} 19 -3.
-- Match the eager initialization and couple only the selected key.
set_option maxHeartbeats 1300000 in
theorem G3adv_eq (mem : VariableAssignment) :
    Pr[ Gm3(H2(FunRO),UU2,A).main () @ &mem : §res ] =
    Pr[ Gm3(H2(FunRO),UU2,A).main_0adv () @ &mem : §res ] := by
  byequiv
  equiv_proc
  stmt_swap{1} 10 8
  stmt_swap{1} 9 8
  stmt_swap{2} 19 -10
  stmt_swap{2} 10 7
  equiv_rnd
  equiv_call (_ : ={H1.bad,H2.merr,H2.mtgt,H2.invert,J.RF.m,FunRO.f,RO2.RO.m,
    KEMROMx2.CCA.cstar,KEMROMx2.CCA.sk,UU2.lD})
  · equiv_proc; stmt_sp; stmt_if
    · ec_progress
    · stmt_inline*; stmt_sp; stmt_if
      · ec_progress
      all_goals equiv_auto
    · equiv_auto
  · equiv_proc; equiv_auto
  · equiv_proc; stmt_inline*; equiv_auto
    ec_prep
  equiv_seq 16 16 : (={glob A} ∧ ={b,pk,cm,H1.bad,H2.merr,H2.mtgt,H2.invert,J.RF.m,FunRO.f,RO2.RO.m,
    KEMROMx2.CCA.cstar,KEMROMx2.CCA.sk,UU2.lD})
  · stmt_inline*; stmt_wp; equiv_rnd; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp
    equiv_while (={l,m} ∧ ={glob A} ∧ ={H1.bad,H2.merr,H2.invert,J.RF.m})
    · equiv_auto; ec_progress
    equiv_auto; ec_progress
  have hk := (is_lossless_iff_expected _).mp dkey_ll
  equiv_case (§b{1})
  · equiv_rnd{1}; equiv_auto; intros
    refine ⟨hk, ?_⟩
    intros
    constructor
    · grind
    ec_progress
  · stmt_swap{1} 1 1; equiv_rnd{1}; equiv_auto; intros
    refine ⟨hk, ?_⟩
    intros
    constructor
    · grind
    ec_progress

end
end MLKEM.Security.Specification.FO_UU
