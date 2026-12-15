import Zswap.Security.Specification.FO_UU.Inversion.InversionGame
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

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

-- The second oracle touches the challenge, the error log and both tables.
@[fp_bound] theorem fvP_H2BOW : FVP.fvP H2BOW ≤
    (FunRO.f.footprint ⊔ (KEMROMx2.CCA.sk.footprint ⊔ (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔ (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ RO2.RO.m.footprint)))))))) := by
  fp_module_using [fvP_RO_x2E_get1] (Lens.pair FunRO.f (Lens.pair KEMROMx2.CCA.sk (Lens.pair KEMROMx2.CCA.cstar (Lens.pair H1.bad (Lens.pair H2.mtgt (Lens.pair H2.invert (Lens.pair H2.merr (Lens.pair UU2.lD RO2.RO.m))))))))

-- The second oracle touches the challenge, the error log and both tables.
set_option maxHeartbeats 600000 in
@[fp_bound] theorem fvP_BOWHash : FVP.fvP BOWHash ≤
    (FunRO.f.footprint ⊔ (KEMROMx2.CCA.sk.footprint ⊔ (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔ (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ RO2.RO.m.footprint)))))))) := by
  fp_module_using [fvP_H2BOW] (Lens.pair FunRO.f (Lens.pair KEMROMx2.CCA.sk (Lens.pair KEMROMx2.CCA.cstar (Lens.pair H1.bad (Lens.pair H2.mtgt (Lens.pair H2.invert (Lens.pair H2.merr (Lens.pair UU2.lD RO2.RO.m))))))))

end Zswap.Security.Specification.FO_UU
