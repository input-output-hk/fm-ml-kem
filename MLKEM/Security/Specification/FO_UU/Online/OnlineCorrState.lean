import MLKEM.Security.Specification.FO_UU.Online.OracleProjection
import MLKEM.Security.Specification.FO_UU.Inversion.InversionFailure
import MLKEM.Security.Specification.FO_UU.Online.OracleTests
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
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf}


-- Check the nested oracle applications and the reduction's global writes.
set_option maxHeartbeats 2400000 in
@[fp_bound] theorem fvP_BUUC : FVP.fvP BUUC ≤
    FVP.fvP A ⊔
      (KEMROMx2.CCA.sk.footprint ⊔ (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔ (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ (RO2.RO.m.footprint ⊔ (J.RF.m.footprint ⊔ (CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint)))))))))) := by
  fp_module_using [fvP_H2B] (Lens.pair KEMROMx2.CCA.sk (Lens.pair KEMROMx2.CCA.cstar (Lens.pair H1.bad (Lens.pair H2.mtgt (Lens.pair H2.invert (Lens.pair H2.merr (Lens.pair UU2.lD (Lens.pair RO2.RO.m (Lens.pair J.RF.m (Lens.pair CountHx2.c_ht CountHx2.c_hu))))))))))

-- Check the nested oracle applications and the reduction's global writes.
set_option maxHeartbeats 2400000 in
@[fp_bound] theorem fvP_BUUCI : FVP.fvP BUUCI ≤
    FVP.fvP A ⊔
      (KEMROMx2.CCA.sk.footprint ⊔ (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔ (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ (RO2.RO.m.footprint ⊔ (J.RF.m.footprint ⊔ (CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint)))))))))) := by
  fp_module_using [fvP_H2B] (Lens.pair KEMROMx2.CCA.sk (Lens.pair KEMROMx2.CCA.cstar (Lens.pair H1.bad (Lens.pair H2.mtgt (Lens.pair H2.invert (Lens.pair H2.merr (Lens.pair UU2.lD (Lens.pair RO2.RO.m (Lens.pair J.RF.m (Lens.pair CountHx2.c_ht CountHx2.c_hu))))))))))

end
end MLKEM.Security.Specification.FO_UU
