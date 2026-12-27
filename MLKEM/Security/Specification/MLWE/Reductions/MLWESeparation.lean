import MLKEM.Security.Specification.MLWE.Reductions.MLWEAdversaries

/-! The two CPA and four correctness reductions preserve separation
from the generator coins and the noise game. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

-- Both trials own the sampled coins. Correctness also uses two noise variables.
scoped notation "cpaCoins(" n ", " R ", " seed ", " slots ")" =>
  {Lens.globalVarName (@MLWE_PKE_Hash.Coins.kg n R seed _ _ slots)} ∪
  {Lens.globalVarName (@MLWE_PKE_Hash.Coins.enc n R _ slots)}

scoped notation "corrCoins(" n ", " R ", " seed ", " slots ")" =>
  cpaCoins(n, R, seed, slots) ∪
  {Lens.globalVarName (@MLWE_PKE_Hash.CB.n1 R _ slots)} ∪
  {Lens.globalVarName (@MLWE_PKE_Hash.CB.n2 R _ slots)}

uu_variables

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

section
declare module A <: KEMROM.CCA_ADV {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu,
  -KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar, -KEMROM.CCA.sk, -KEMROM.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.FRO.m, -RO2.RO.m} with glob RA

variable [hu : RestrictedRegion RA uuState]
  [ht : RestrictedRegion RA ttState]

variable (slots : String) {n : ℕ} {R seed : Type} [Inhabited R] [Inhabited seed]

variable [hm : RestrictedRegion RA corrCoins(n, R, seed, slots)]

variable [Countable ciphertext]
attribute [local instance] adapter_declared

include hm
theorem RIND_declared : Module.Declared RIND cpaCoins(n, R, seed, slots) := by
  unfold RIND K_BUUOWMod
  fp_disjoint

theorem ROWLq_declared : Module.Declared ROWLq cpaCoins(n, R, seed, slots) := by
  unfold ROWLq K_BUUOWMod
  fp_disjoint

theorem RC_declared : Module.Declared RC corrCoins(n, R, seed, slots) := by
  unfold RC K_BUUC
  fp_disjoint

theorem RCI_declared : Module.Declared RCI corrCoins(n, R, seed, slots) := by
  unfold RCI K_BUUCI
  fp_disjoint

theorem RCorr_declared : Module.Declared RCorr corrCoins(n, R, seed, slots) := by
  unfold RCorr K_RecoveryCorr RecoveryCorr RecoveryAdversary
  fp_disjoint

theorem ROW_declared : Module.Declared ROW corrCoins(n, R, seed, slots) := by
  unfold ROW K_BUUOWMod
  fp_disjoint

end
end MLKEM.Security.Specification.FO_UU
