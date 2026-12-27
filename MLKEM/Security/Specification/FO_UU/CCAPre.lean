import MLKEM.Security.Specification.FO_UU.IndependentKey.IndependentBound
import MLKEM.Security.Specification.FO_UU.IndependentKey.IndependentTransition
import MLKEM.Security.Specification.FO_UU.Inversion.InversionBound
import MLKEM.Security.Specification.FO_UU.Inversion.InversionFailure
import MLKEM.Security.Specification.FO_UU.Online.OnlineBound
import MLKEM.Security.Specification.FO_UU.Online.OnlineGame
import MLKEM.Security.Specification.FO_UU.Online.OracleTests
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound
import MLKEM.Security.Specification.FO_UU.Simulation.FailureBound
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationBound

/-! FO_UU.ec 1236–1255, 1320–1339 and 1415–1441. The proof of
`conclusion_cca_pre` follows the game hops in source order. The triangle
inequality and linear arithmetic discharge EasyCrypt's final smt step. -/

set_option ec.strict true
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf}

-- Check the two clones of RO.m through named globals before applying the
-- finite-oracle comparison. Both correctness reductions use the same state.
noncomputable def corrGlobals : Finset VariableName := by
  ec_region KEMROMx2.CCA.sk, KEMROMx2.CCA.cstar, H1.bad, H2.mtgt, H2.invert,
    H2.merr, UU2.lD, RO2.RO.m, J.RF.m, CountHx2.c_ht, CountHx2.c_hu

noncomputable def owGlobals : Finset VariableName :=
  corrGlobals ∪ (by ec_region H2BOWMod.crd, H2BOWMod.mf)

-- All three reductions leave the first oracle private.
theorem eager_region : RestrictedRegion (globalsOfModule A ∪ owGlobals)
    (by ec_region RO1.RO.m, RO1.FRO.m, FunRO.f) := by fp_disjoint

local instance : Module.Declared BUUC (by ec_region RO1.RO.m, RO1.FRO.m, FunRO.f) :=
  declared_of_region (globalsOfModule A ∪ owGlobals) (r := eager_region)

local instance : Module.Declared BUUCI (by ec_region RO1.RO.m, RO1.FRO.m, FunRO.f) :=
  declared_of_region (globalsOfModule A ∪ owGlobals) (r := eager_region)

set_option maxHeartbeats 1500000 in
local instance : Module.Declared BUUOWMod (by ec_region RO1.RO.m, RO1.FRO.m, FunRO.f) :=
  declared_of_region (globalsOfModule A ∪ owGlobals) (r := eager_region)

-- EC: have := RO1E.pr_FinRO_FunRO_D _ DG2 &m () idfun.
theorem corr_goal_eagerC [Countable randomness] (mem : VariableAssignment) :
    Pr[ T.PKEROM.Correctness_Adv(FunRO,T.TT,BUUC).main () @ &mem : §res ] =
    Pr[ T.PKEROM.Correctness_Adv(RO1.RO.asRO,T.TT,BUUC).main () @ &mem : §res ] := by
  exact corr_goal_eager(BUUC) mem

theorem corr_goal_eagerCI [Countable randomness] (mem : VariableAssignment) :
    Pr[ T.PKEROM.Correctness_Adv(FunRO,T.TT,BUUCI).main () @ &mem : §res ] =
    Pr[ T.PKEROM.Correctness_Adv(RO1.RO.asRO,T.TT,BUUCI).main () @ &mem : §res ] := by
  exact corr_goal_eager(BUUCI) mem

variable [Countable ciphertext]

theorem corr_goal_eagerOW [Countable randomness] (mem : VariableAssignment) :
    Pr[ T.PKEROM.OW_PCVA(RO1.RO.asRO,T.TT,BUUOWMod).main () @ &mem : §res ] =
    Pr[ T.PKEROM.OW_PCVA(FunRO,T.TT,BUUOW).main () @ &mem : §res ] := by
  -- EC: rewrite (owmod &m).
  rw [owmod mem, ow_goal_eager(BUUOWMod) mem]

end

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf} with glob RA

variable [Countable ciphertext]

/-- FO_UU.conclusion_cca_pre with both correctness reductions and the
one-way reduction using the ordinary random oracle. -/
theorem conclusion_cca_pre [Countable randomness] (mem : VariableAssignment)
    (A_ll : CCAx2Lossless(A, RA)) :
    |Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] - 1/2| ≤
      |Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] -
        Pr[ J.IND(J.RF,D).main () @ &mem : §res ]| +
      Pr[ T.PKEROM.Correctness_Adv(RO1.RO.asRO,T.TT,BUUC).main () @ &mem : §res ] +
      Pr[ T.PKEROM.Correctness_Adv(RO1.RO.asRO,T.TT,BUUCI).main () @ &mem : §res ] +
      Pr[ T.PKEROM.OW_PCVA(RO1.RO.asRO,T.TT,BUUOWMod).main () @ &mem : §res ] := by
  -- EC: rewrite (corr_goal_eagerOW &m) -(corr_goal_eagerC &m) -(corr_goal_eagerCI &m).
  rw [corr_goal_eagerOW mem, ← corr_goal_eagerC mem, ← corr_goal_eagerCI mem]
  -- EC: have hop1 := (Gm0_Gm1 &m).
  have hop1 := Gm0_Gm1 mem
  -- EC: have  := G1_G2 &m A_ll.
  have hop2 := G1_G2 mem A_ll
  -- EC: have <- := uu_goal_eager &m.
  rw [uu_goal_eager mem] at hop1
  -- EC: have bd := bound_bad &m.
  have bd := bound_bad mem
  -- EC: have hop3 :=  G2_G3 &m A_ll.
  have hop3 := G2_G3 mem A_ll
  -- EC: have inv := bound_invert &m A_ll.
  have inv := bound_invert mem A_ll
  -- EC: have bd2 := bound_bad2 &m.
  have bd2 := bound_bad2 mem
  -- EC: have nowin := G3adv &m A_ll.
  have nowin := G3adv mem A_ll
  -- EC: by smt().
  rw [nowin] at hop3
  rw [← hop1, add_assoc, add_assoc]
  refine (abs_sub_le _ _ _).trans (add_le_add le_rfl ?_)
  refine (abs_sub_le _ _ _).trans (add_le_add (hop2.trans bd) ?_)
  linarith only [hop3, (abs_le.mp inv).1, bd2]

end

/-! ### Intermediate estimates

These two further bounds isolate the inversion event and the transition
to eager sampling. They allow weaker state exclusions than the complete
proof above. Both are checked independently by the security audit. -/

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu} with glob RA

variable [Countable ciphertext]

/-- First part of FO_UU.conclusion_cca_pre. The last term still needs
the one-way reduction and the eager oracles still need removal. -/
theorem cca_to_inversion [Countable randomness] (mem : VariableAssignment)
    (A_ll : CCAx2Lossless(A, RA)) :
    |Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] - 1/2| ≤
      |Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] -
        Pr[ J.IND(J.RF,D).main () @ &mem : §res ]| +
      Pr[ T.PKEROM.Correctness_Adv(FunRO,T.TT,BUUC).main () @ &mem : §res ] +
      Pr[ Gm3(H2(FunRO),UU2,A).main () @ &mem : §H2.invert ] := by
  have hop1 := Gm0_Gm1 mem
  have hop2 := G1_G2 mem A_ll
  rw [uu_goal_eager mem] at hop1
  have bd := bound_bad mem
  have hop3 := G2_G3 mem A_ll
  have nowin := G3adv mem A_ll
  rw [nowin] at hop3
  have h := hop2.trans bd
  rw [← hop1]
  exact (abs_sub_le _ _ _).trans (add_le_add (le_trans (abs_sub_le _ _ _) (add_le_add le_rfl h)) hop3)

end

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc} with glob RA

variable [Countable ciphertext]

/-- FO_UU.conclusion_cca_pre before removing eager sampling.
The three reduction games still use FunRO. -/
theorem cca_to_eager_ow [Countable randomness] (mem : VariableAssignment)
    (A_ll : CCAx2Lossless(A, RA)) :
    |Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] - 1/2| ≤
      |Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] -
        Pr[ J.IND(J.RF,D).main () @ &mem : §res ]| +
      Pr[ T.PKEROM.Correctness_Adv(FunRO,T.TT,BUUC).main () @ &mem : §res ] +
      Pr[ T.PKEROM.Correctness_Adv(FunRO,T.TT,BUUCI).main () @ &mem : §res ] +
      Pr[ T.PKEROM.OW_PCVA(FunRO,T.TT,BUUOW).main () @ &mem : §res ] := by
  have h := cca_to_inversion mem A_ll
  have inv := (abs_le.mp (bound_invert mem A_ll)).1
  have bd2 := bound_bad2 mem
  rw [add_assoc]
  refine h.trans (add_le_add le_rfl ?_)
  linarith only [inv, bd2]

end
end MLKEM.Security.Specification.FO_UU
