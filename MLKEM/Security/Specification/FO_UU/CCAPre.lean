import MLKEM.Security.Specification.FO_UU.Online.OnlineBound
import MLKEM.Security.Specification.FO_UU.Online.OnlineCorrState
import MLKEM.Security.Specification.FO_UU.Online.OnlineOWState
import MLKEM.Security.Specification.FO_UU.EagerCCA
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound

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
  letI : Module.Declared BUUC (RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔ FunRO.f.footprint) :=
    ⟨by fp_finite, fvP_BUUC.trans (by fp_disjoint)⟩
  exact corr_goal_eager BUUC mem

theorem corr_goal_eagerCI [Countable randomness] (mem : VariableAssignment) :
    Pr[ T.PKEROM.Correctness_Adv(FunRO,T.TT,BUUCI).main () @ &mem : §res ] =
    Pr[ T.PKEROM.Correctness_Adv(RO1.RO.asRO,T.TT,BUUCI).main () @ &mem : §res ] := by
  letI : Module.Declared BUUCI (RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔ FunRO.f.footprint) :=
    ⟨by fp_finite, fvP_BUUCI.trans (by fp_disjoint)⟩
  exact corr_goal_eager BUUCI mem

variable [Countable ciphertext]

theorem corr_goal_eagerOW [Countable randomness] (mem : VariableAssignment) :
    Pr[ T.PKEROM.OW_PCVA(RO1.RO.asRO,T.TT,BUUOWMod).main () @ &mem : §res ] =
    Pr[ T.PKEROM.OW_PCVA(FunRO,T.TT,BUUOW).main () @ &mem : §res ] := by
  -- EC: rewrite (owmod &m).
  letI : Module.Declared BUUOWMod (RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔ FunRO.f.footprint) :=
    ⟨by fp_finite, fvP_BUUOWMod.trans (by fp_disjoint)⟩
  rw [owmod mem, ow_goal_eager BUUOWMod mem]

-- Restrict the adversary footprint to the variables used in the eager games.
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
  letI : Module.Declared A (KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔
      RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔ RO2.RO.m.footprint ⊔ J.PRF.k.footprint ⊔
      J.RF.m.footprint ⊔ FunRO.f.footprint ⊔ UU2.lD.footprint ⊔ H1.bad.footprint ⊔
      H2.merr.footprint ⊔ H2.invert.footprint ⊔ H2.mtgt.footprint ⊔
      CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint ⊔
      T.PKEROM.OW_PCVA.sk.footprint ⊔ T.PKEROM.OW_PCVA.cc.footprint) :=
    ⟨by fp_finite, by fp_disjoint⟩
  letI : Footprint.Restricted RA (KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔
      RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔ RO2.RO.m.footprint ⊔ J.PRF.k.footprint ⊔
      J.RF.m.footprint ⊔ FunRO.f.footprint ⊔ UU2.lD.footprint ⊔ H1.bad.footprint ⊔
      H2.merr.footprint ⊔ H2.invert.footprint ⊔ H2.mtgt.footprint ⊔
      CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint ⊔
      T.PKEROM.OW_PCVA.sk.footprint ⊔ T.PKEROM.OW_PCVA.cc.footprint) :=
    ⟨(inferInstance : Footprint.Restricted RA RO1.RO.m.footprint).finite,by fp_disjoint⟩
  exact cca_to_eager_ow mem A_ll

end
end MLKEM.Security.Specification.FO_UU
