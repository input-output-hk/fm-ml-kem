import MLKEM.Security.Specification.FO_UU.IndependentKey.IndependentBound
import MLKEM.Security.Specification.FO_UU.IndependentKey.IndependentTransition
import MLKEM.Security.Specification.FO_UU.Inversion.InversionBound
import MLKEM.Security.Specification.FO_UU.Inversion.InversionFailure
import MLKEM.Security.Specification.FO_UU.Online.OnlineBound
import MLKEM.Security.Specification.FO_UU.Online.OnlineCorrState
import MLKEM.Security.Specification.FO_UU.Online.OnlineOWState
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound
import MLKEM.Security.Specification.FO_UU.Simulation.FailureBound
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationBound

/-! FO_UU.ec 1236–1255, 1320–1339 and 1415–1441. The proof of
`conclusion_cca_pre` follows the game hops in source order. The triangle
inequality and linear arithmetic discharge EasyCrypt's final smt step. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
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
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf} with glob RA

-- EC: have := RO1E.pr_FinRO_FunRO_D _ DG2 &m () idfun.
theorem corr_goal_eagerC [Countable randomness] (mem : VariableAssignment) :
    Pr[ T.PKEROM.Correctness_Adv(FunRO,T.TT,BUUC).main () @ &mem : §res ] =
    Pr[ T.PKEROM.Correctness_Adv(RO1.RO.asRO,T.TT,BUUC).main () @ &mem : §res ] := by
  exact corr_goal_eager(cloneName, params, BUUC) mem

theorem corr_goal_eagerCI [Countable randomness] (mem : VariableAssignment) :
    Pr[ T.PKEROM.Correctness_Adv(FunRO,T.TT,BUUCI).main () @ &mem : §res ] =
    Pr[ T.PKEROM.Correctness_Adv(RO1.RO.asRO,T.TT,BUUCI).main () @ &mem : §res ] := by
  exact corr_goal_eager(cloneName, params, BUUCI) mem

variable [Countable ciphertext]

theorem corr_goal_eagerOW [Countable randomness] (mem : VariableAssignment) :
    Pr[ T.PKEROM.OW_PCVA(RO1.RO.asRO,T.TT,BUUOWMod).main () @ &mem : §res ] =
    Pr[ T.PKEROM.OW_PCVA(FunRO,T.TT,BUUOW).main () @ &mem : §res ] := by
  -- EC: rewrite (owmod &m).
  rw [owmod mem, ow_goal_eager(cloneName, params, BUUOWMod) mem]

/-- FO_UU.conclusion_cca_pre with both correctness reductions and the
one-way reduction using the ordinary random oracle. -/
theorem conclusion_cca_pre [Countable randomness] (mem : VariableAssignment)
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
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
  have hop2 := G1_G2(cloneName, params, A, RA) mem A_ll
  -- EC: have <- := uu_goal_eager &m.
  rw [uu_goal_eager mem] at hop1
  -- EC: have bd := bound_bad &m.
  have bd := bound_bad mem
  -- EC: have hop3 :=  G2_G3 &m A_ll.
  have hop3 := G2_G3(cloneName, params, A, RA) mem A_ll
  -- EC: have inv := bound_invert &m A_ll.
  have inv := bound_invert(cloneName, params, A, RA) mem A_ll
  -- EC: have bd2 := bound_bad2 &m.
  have bd2 := bound_bad2 mem
  -- EC: have nowin := G3adv &m A_ll.
  have nowin := G3adv(cloneName, params, A, RA) mem A_ll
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
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    |Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] - 1/2| ≤
      |Pr[ J.IND(J.PRF,D).main () @ &mem : §res ] -
        Pr[ J.IND(J.RF,D).main () @ &mem : §res ]| +
      Pr[ T.PKEROM.Correctness_Adv(FunRO,T.TT,BUUC).main () @ &mem : §res ] +
      Pr[ Gm3(H2(FunRO),UU2,A).main () @ &mem : §H2.invert ] := by
  have hop1 := Gm0_Gm1 mem
  have hop2 := G1_G2(cloneName, params, A, RA) mem A_ll
  rw [uu_goal_eager mem] at hop1
  have bd := bound_bad mem
  have hop3 := G2_G3(cloneName, params, A, RA) mem A_ll
  have nowin := G3adv(cloneName, params, A, RA) mem A_ll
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
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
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
