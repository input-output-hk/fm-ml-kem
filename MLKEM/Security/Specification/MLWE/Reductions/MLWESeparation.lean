import MLKEM.Security.Specification.MLWE.Reductions.MLWEAdversaries

/-! The two CPA and four correctness reductions preserve separation
from the generator coins and the noise game. The TT clone needs its
own footprint hints because Gaudi matches these at reducible transparency. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

/-- Solve a reduction's declaration from the private region of its adversary.
Pass the induced bound on the module itself to Gaudi's footprint solver. -/
scoped macro "fp_declared " A:ident h:ident : tactic =>
  `(tactic| (
    have := (Module.ECGlob.le (A := $A)).trans ($h).restr
    exact ⟨by fp_finite, by fp_disjoint⟩))

-- Both trials own the sampled coins. Correctness also uses two noise variables.
scoped notation "cpaCoins(" n ", " R ", " seed ", " slots ")" =>
  Lens.footprint (@MLWE_PKE_Hash.Coins.kg n R seed _ _ slots) ⊔
  Lens.footprint (@MLWE_PKE_Hash.Coins.enc n R _ slots)

scoped notation "corrCoins(" n ", " R ", " seed ", " slots ")" =>
  cpaCoins(n, R, seed, slots) ⊔
  Lens.footprint (@MLWE_PKE_Hash.CB.n1 R _ slots) ⊔
  Lens.footprint (@MLWE_PKE_Hash.CB.n2 R _ slots)

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

section
declare module A <: KEMROM.CCA_ADV {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu,
  -KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar, -KEMROM.CCA.sk, -KEMROM.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.FRO.m, -RO2.RO.m} with glob RA

variable [hu : Footprint.Restricted RA uuState]
  [ht : Footprint.Restricted RA ttState]

variable (slots : String) {n : ℕ} {R seed : Type} [Inhabited R] [Inhabited seed]

variable [hm : Footprint.Restricted RA corrCoins(n, R, seed, slots)]

variable [Countable ciphertext]
attribute [local fp_bound] T.fvP_AdvOW T.fvP_AdvOWL_query T.fvP_BasePKE T.fvP_AdvCorr
attribute [local instance] adapter_declared

include hm
theorem RIND_declared : Module.Declared RIND cpaCoins(n, R, seed, slots) := by
  unfold RIND K_BUUOWMod
  fp_declared A hm

theorem ROWLq_declared : Module.Declared ROWLq cpaCoins(n, R, seed, slots) := by
  unfold ROWLq K_BUUOWMod
  fp_declared A hm

theorem RC_declared : Module.Declared RC corrCoins(n, R, seed, slots) := by
  unfold RC K_BUUC
  fp_declared A hm

theorem RCI_declared : Module.Declared RCI corrCoins(n, R, seed, slots) := by
  unfold RCI K_BUUCI
  fp_declared A hm

theorem RCorr_declared : Module.Declared RCorr corrCoins(n, R, seed, slots) := by
  haveI : Module.Declared K_BUUOWMod ttState := by
    unfold K_BUUOWMod
    fp_declared A ht
  unfold RCorr K_RecoveryCorr RecoveryCorr
  fp_declared A hm

theorem ROW_declared : Module.Declared ROW corrCoins(n, R, seed, slots) := by
  unfold ROW K_BUUOWMod
  fp_declared A hm

end
end MLKEM.Security.Specification.FO_UU
