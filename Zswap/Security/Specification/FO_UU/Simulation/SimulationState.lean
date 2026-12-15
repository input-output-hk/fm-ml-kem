import Zswap.Security.Specification.FO_UU.Simulation.SimulationStart
import Zswap.Security.Specification.FO_UU.Simulation.SimulationHash
import Zswap.Security.Specification.FO_UU.Simulation.SimulationDecrypt
import Zswap.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

@[fp_bound] theorem fvP_RO_x2E_get1 : FVP.fvP RO_x2E.get1 ≤ FunRO.f.footprint := by
  unfold RO_x2E.get1
  simp only [PairU.apply_simp, KEMROMx2.Oracle_x2.get1.mk_simp, PairU.get1.apply_simp]
  fp_module FunRO.f

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

@[fp_bound] theorem fvP_H1_get2 : FVP.fvP H1.get2 ≤
    (FunRO.f.footprint ⊔ (KEMROMx2.CCA.sk.footprint ⊔ (H1.bad.footprint ⊔ RO2.RO.m.footprint))) := by
  fp_module_using [fvP_RO_x2E_get1] (Lens.pair FunRO.f (Lens.pair KEMROMx2.CCA.sk (Lens.pair H1.bad RO2.RO.m)))

-- The second oracle touches the challenge, the error log and both tables.
@[fp_bound] theorem fvP_H2 : FVP.fvP H2 ≤
    (FunRO.f.footprint ⊔ (KEMROMx2.CCA.sk.footprint ⊔ (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔ (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ RO2.RO.m.footprint)))))))) := by
  fp_module_using [fvP_RO_x2E_get1] (Lens.pair FunRO.f (Lens.pair KEMROMx2.CCA.sk (Lens.pair KEMROMx2.CCA.cstar (Lens.pair H1.bad (Lens.pair H2.mtgt (Lens.pair H2.invert (Lens.pair H2.merr (Lens.pair UU2.lD RO2.RO.m))))))))

@[fp_bound] theorem fvP_KEMROMx2_CCA_O : FVP.fvP KEMROMx2.CCA.O ≤
    (KEMROMx2.CCA.sk.footprint ⊔ KEMROMx2.CCA.cstar.footprint) := by
  fp_module (Lens.pair KEMROMx2.CCA.sk KEMROMx2.CCA.cstar)

@[fp_bound] theorem fvP_UU1RF : FVP.fvP UU1RF ≤
    J.RF.m.footprint := by
  fp_module J.RF.m

@[fp_bound] theorem fvP_UU2 : FVP.fvP UU2 ≤
    UU2.lD.footprint ⊔ J.RF.m.footprint := by
  fp_module (Lens.pair UU2.lD J.RF.m)

-- Reuse the bound for the closed first oracle.
@[fp_bound] theorem fvP_H1 : FVP.fvP H1 ≤
    (FunRO.f.footprint ⊔ (KEMROMx2.CCA.sk.footprint ⊔ (H1.bad.footprint ⊔ RO2.RO.m.footprint))) := by
  fp_module_using [fvP_RO_x2E_get1] (Lens.pair FunRO.f (Lens.pair KEMROMx2.CCA.sk (Lens.pair H1.bad RO2.RO.m)))

end Zswap.Security.Specification.FO_UU
