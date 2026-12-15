import Zswap.Security.Specification.FO_TT.Validity.ValidityGames
import Zswap.Security.Specification.FO_TT.Correctness.LazyOracle

import Zswap.Security.Specification.Gaudi.MixedFootprint

set_option ec.strict true
namespace Zswap.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc}

variable [Countable randomness]

module G_PCO using (O : RO.RO_T) {
  proc distinguish = G(A,PCO(O),O).distinguish;
}
module G_PCO1 using (O : RO.RO_T) {
  proc distinguish = G(A,PCO1(O),O).distinguish;
}

@[fp_bound] theorem fvP_G_PCO : FVP.fvP G_PCO.distinguish ≤ FVP.fvP A ⊔
    (PKEROM.OW_PCVA.sk.footprint ⊔ PKEROM.OW_PCVA.cc.footprint) := by
  fp_module_mixed (Lens.pair PKEROM.OW_PCVA.sk PKEROM.OW_PCVA.cc)

theorem G_PCO_lazy (mem : VariableAssignment) :
    Pr[ G(A,PCO(RO.RO.asRO),RO.RO.asRO).distinguish () @ &mem : §res ] =
    Pr[ G(A,PCO(RO.LRO),RO.LRO).distinguish () @ &mem : §res ] := by
  -- EC: by byequiv (RO.FullEager.RO_LRO_D (<:G_PCO) hll).
  byequiv
  have H := RO.FullEager.RO_LRO_D G_PCO.distinguish (fun _ => randd_ll)
  simp only [G_PCO.distinguish.apply_simp] at H
  refine prhlProc_conseq H ?_ ?_
  · rintro _ _ _ _ h; simp_all
  · rintro _ _ _ _ h; simp_all

@[fp_bound] theorem fvP_G_PCO1 : FVP.fvP G_PCO1.distinguish ≤ FVP.fvP A ⊔
    (PKEROM.OW_PCVA.sk.footprint ⊔ PKEROM.OW_PCVA.cc.footprint) := by
  fp_module_mixed (Lens.pair PKEROM.OW_PCVA.sk PKEROM.OW_PCVA.cc)

theorem G_PCO1_lazy (mem : VariableAssignment) :
    Pr[ G(A,PCO1(RO.RO.asRO),RO.RO.asRO).distinguish () @ &mem : §res ] =
    Pr[ G(A,PCO1(RO.LRO),RO.LRO).distinguish () @ &mem : §res ] := by
  -- EC: by byequiv (RO.FullEager.RO_LRO_D (<:G_PCO1) hll).
  byequiv
  have H := RO.FullEager.RO_LRO_D G_PCO1.distinguish (fun _ => randd_ll)
  simp only [G_PCO1.distinguish.apply_simp] at H
  refine prhlProc_conseq H ?_ ?_
  · rintro _ _ _ _ h; simp_all
  · rintro _ _ _ _ h; simp_all

end
end Zswap.Security.Specification.FO_TT
