import Zswap.Security.Specification.FO_UU.Online.OnlineGame
import Zswap.Security.Specification.FO_UU.Inversion.InversionFailure
import Zswap.Security.Specification.FO_UU.Online.OracleTests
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

-- H2B projects get2 out of H2, whose get1 reads the eager function.
-- Reduce this projection before bounding the globals read by get2 alone.
@[fp_bound] theorem fvP_H2B_get2 : FVP.fvP H2B.get2 ≤
    (KEMROMx2.CCA.sk.footprint ⊔ (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔ (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ RO2.RO.m.footprint))))))) := by
  have he : H2B.get2 = H2.get2 := by
    apply GaudisCrypt.Module.ext
    unfold H2B.get2 H2
    simp
    rw [ModuleExpression.reduce_abs_cong (a := .snd _) rfl]
    rw [← ModuleExpression.reduce_snd_inner, ← ModuleExpression.reduce_snd_inner (.app _ _),
      ModuleExpression.reduce_app_left, ModuleExpression.reduce_beta]
    reduce_simp
    simp only [GaudisCrypt.Module.substituteSimultaneously_expression, ModuleExpression.reduce_snd_inner, ModuleExpression.reduce_snd]
    unfold H2.get2
    simp only [GaudisCrypt.Module.toModule_expression, ModuleExpression.reduce_app_left,
      ModuleExpression.reduce_beta]
    reduce_simp
    simp only [GaudisCrypt.Module.substituteSimultaneously_expression]
    symm; apply ModuleExpression.reduce_abs_cong; rfl
  rw [he]
  fp_module (Lens.pair KEMROMx2.CCA.sk (Lens.pair KEMROMx2.CCA.cstar (Lens.pair H1.bad (Lens.pair H2.mtgt (Lens.pair H2.invert (Lens.pair H2.merr (Lens.pair UU2.lD RO2.RO.m)))))))

-- Check the nested oracle applications and the reduction's global writes.
@[fp_bound] theorem fvP_H2B : FVP.fvP H2B ≤
    (KEMROMx2.CCA.sk.footprint ⊔ (KEMROMx2.CCA.cstar.footprint ⊔ (H1.bad.footprint ⊔ (H2.mtgt.footprint ⊔ (H2.invert.footprint ⊔ (H2.merr.footprint ⊔ (UU2.lD.footprint ⊔ RO2.RO.m.footprint))))))) := by
  fp_module_using [fvP_H2B_get2] (Lens.pair KEMROMx2.CCA.sk (Lens.pair KEMROMx2.CCA.cstar (Lens.pair H1.bad (Lens.pair H2.mtgt (Lens.pair H2.invert (Lens.pair H2.merr (Lens.pair UU2.lD RO2.RO.m)))))))

end Zswap.Security.Specification.FO_UU
