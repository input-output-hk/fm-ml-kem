import MLKEM.Security.Specification.FO_UU.CCAToInversion
import MLKEM.Security.Specification.FO_UU.Inversion.InversionBound
import MLKEM.Security.Specification.FO_UU.Inversion.InversionFailure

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
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc} with glob RA

variable [Countable ciphertext]

-- Pass the smaller adversary footprint to the first half of the chain.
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
  -- EC: have inv := bound_invert &m A_ll. have bd2 := bound_bad2 &m.
  letI : Module.Declared A (KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔
      RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔ RO2.RO.m.footprint ⊔ J.PRF.k.footprint ⊔
      J.RF.m.footprint ⊔ FunRO.f.footprint ⊔ UU2.lD.footprint ⊔ H1.bad.footprint ⊔
      H2.merr.footprint ⊔ H2.invert.footprint ⊔ H2.mtgt.footprint ⊔
      CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint) :=
    ⟨by fp_finite, by fp_disjoint⟩
  letI : Footprint.Restricted RA (KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint ⊔
      RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔ RO2.RO.m.footprint ⊔ J.PRF.k.footprint ⊔
      J.RF.m.footprint ⊔ FunRO.f.footprint ⊔ UU2.lD.footprint ⊔ H1.bad.footprint ⊔
      H2.merr.footprint ⊔ H2.invert.footprint ⊔ H2.mtgt.footprint ⊔
      CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint) :=
    ⟨(inferInstance : Footprint.Restricted RA RO1.RO.m.footprint).finite,by fp_disjoint⟩
  have h := cca_to_inversion mem A_ll
  have inv := (abs_le.mp (bound_invert mem A_ll)).1
  have bd2 := bound_bad2 mem
  rw [add_assoc]
  refine h.trans (add_le_add le_rfl ?_)
  linarith only [inv, bd2]

end
end MLKEM.Security.Specification.FO_UU
