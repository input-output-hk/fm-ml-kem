import MLKEM.Security.Specification.FO_UU.Simulation.SimulationStart
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationHash
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationGuess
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

-- Match the eager initialization loop and the two nested adversary calls.
set_option maxHeartbeats 900000 in
theorem G1_G2 (mem : VariableAssignment)
    (A_ll : CCAx2Lossless(A, RA)) :
    |Pr[ Gm1(RO_x2E,A).main () @ &mem : §res ] -
      Pr[ Gm2(H2(FunRO),UU2,A).main () @ &mem : §res ]| ≤
      Pr[ Gm2(H2(FunRO),UU2,A).main () @ &mem : §H1.bad ] := by
  -- EC: byequiv : H1.bad => //. proc;rnd{2};inline {2} 1;wp.
  rw [Gm1_main2 mem]
  byequiv_bad
  equiv_proc; stmt_inline{2} 0; equiv_rnd{2}; stmt_wp
  equiv_call (G1_G2_guess A_ll)
  -- EC: seq 10 10 : ( ... /\ UU2.lD{2} = [] /\ !H1.bad{2}).
  equiv_seq 10 10 : (={glob A} ∧ ={FunRO.f, KEMROMx2.CCA.cstar,
    KEMROMx2.CCA.sk, H1.bad, k1, pk} ∧ §b{1} = §b0{2} ∧
    §J.RF.m{1} = FMap.empty ∧ §RO2.RO.m{1} = FMap.empty ∧
    §RO2.RO.m{2} = FMap.empty ∧ §UU2.lD{2} = [] ∧ ¬ §H1.bad{2})
  · stmt_inline*; equiv_rnd; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp
    equiv_while (={l,m} ∧ ={glob A} ∧ ={H1.bad} ∧ ¬ §H1.bad{2} ∧ §J.RF.m{1} = FMap.empty)
    · equiv_auto; ec_progress
    equiv_auto; ec_progress
  stmt_inline{1} 0; stmt_inline{2} 0
  stmt_wp
  equiv_call G1_G2_get
  ec_globs
  stmt_inline*; equiv_auto
  intros
  have hb := (is_lossless_iff_expected _).mp dbool_ll
  constructor
  · grind [consistent_empty]
  intro r₁ g₁ r₂ g₂ h₁ h₂ h₃
  constructor
  · grind only
  intro s₁ g₃ s₂ g₄ h₄
  grind

end
end MLKEM.Security.Specification.FO_UU
