import MLKEM.Security.Specification.FO_UU.IndependentKey.IndependentTransition
import MLKEM.Security.Specification.FO_UU.IndependentKey.IndependentBound
import MLKEM.Security.Specification.FO_UU.Simulation.FailureBound
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationBound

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

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu} with glob RA

variable [Countable ciphertext]

-- Resolve the smaller adversary footprints of the component reductions.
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
  -- EC: have hop1 := (Gm0_Gm1 &m). have := G1_G2 &m A_ll.
  letI : Module.Declared A (KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔
      RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔ RO2.RO.m.footprint ⊔ J.PRF.k.footprint ⊔
      J.RF.m.footprint ⊔ FunRO.f.footprint ⊔ UU2.lD.footprint ⊔ H1.bad.footprint ⊔
      H2.merr.footprint ⊔ H2.invert.footprint ⊔ H2.mtgt.footprint) :=
    ⟨by fp_finite, by fp_disjoint⟩
  letI : Footprint.Restricted RA (KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔
      RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔ RO2.RO.m.footprint ⊔ J.PRF.k.footprint ⊔
      J.RF.m.footprint ⊔ FunRO.f.footprint ⊔ UU2.lD.footprint ⊔ H1.bad.footprint ⊔
      H2.merr.footprint ⊔ H2.invert.footprint ⊔ H2.mtgt.footprint) :=
    ⟨(inferInstance : Footprint.Restricted RA RO1.RO.m.footprint).finite,by fp_disjoint⟩
  have hop1 := Gm0_Gm1 mem
  have hop2 := G1_G2 mem A_ll
  rw [uu_goal_eager mem] at hop1
  have hop3 := G2_G3 mem A_ll
  have nowin := G3adv mem A_ll
  rw [nowin] at hop3
  have h := hop2.trans (bound_bad mem)
  rw [← hop1]
  exact (abs_sub_le _ _ _).trans (add_le_add (le_trans (abs_sub_le _ _ _) (add_le_add le_rfl h)) hop3)

end
end MLKEM.Security.Specification.FO_UU
