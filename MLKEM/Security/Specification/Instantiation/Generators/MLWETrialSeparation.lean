import MLKEM.Security.Specification.Instantiation.Generators.MLWETrials

/-! The seven concrete adversaries must leave the noise PRF and RF private.
ROWq occurs only in the premises of the source theorem. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC MLKEM.Security.Specification.Formosa
open scoped Classical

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

variable [hm : Footprint.Restricted RA (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint)]
variable [Countable ciphertext]
attribute [local fp_bound] T.fvP_AdvOW T.fvP_AdvOWL_query T.fvP_BasePKE T.fvP_AdvCorr
attribute [local instance] adapter_declared

set_option maxHeartbeats 600000 in
@[fp_bound] theorem fvP_AdvOW_query_outer : FVP.fvP T.AdvOW_query ≤
    (T.O_AdvOW.pk.footprint ⊔ (T.PKEROM.OW_PCVA.cc.footprint ⊔ (T.RO.RO.m.footprint ⊔
      (T.CountO.c_h.footprint ⊔ (T.CountO.c_cvo.footprint ⊔ T.CountO.c_pco.footprint))))) := by
  fp_module_using [T.fvP_AdvH, T.fvP_AdvV] (Lens.pair T.O_AdvOW.pk
    (Lens.pair T.PKEROM.OW_PCVA.cc (Lens.pair T.RO.RO.m
      (Lens.pair T.CountO.c_h (Lens.pair T.CountO.c_cvo T.CountO.c_pco)))))

noncomputable abbrev ROWq : T.Base.CORR_ADV :=
  T.Base.BOWp(T.BasePKE,T.AdvOW_query(K_BUUOWMod))

section
variable (slots : String) {n : ℕ} {R seed : Type} [Inhabited R] [Inhabited seed]

variable [hc : Footprint.Restricted RA corrCoins(n, R, seed, slots)]
include hc
theorem ROWq_declared : Module.Declared ROWq corrCoins(n, R, seed, slots) := by
  unfold ROWq K_BUUOWMod
  fp_declared A hc

end

include hm
theorem ROWq_noise : Module.Declared ROWq (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  unfold ROWq K_BUUOWMod
  fp_declared A hm

theorem RIND_noise : Module.Declared RIND (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  unfold RIND K_BUUOWMod
  fp_declared A hm

theorem ROWLq_noise : Module.Declared ROWLq (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  unfold ROWLq K_BUUOWMod
  fp_declared A hm

theorem RC_noise : Module.Declared RC (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  unfold RC K_BUUC
  fp_declared A hm

theorem RCI_noise : Module.Declared RCI (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  unfold RCI K_BUUCI
  fp_declared A hm

theorem RCorr_noise : Module.Declared RCorr (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  haveI : Module.Declared K_BUUOWMod ttState := by
    unfold K_BUUOWMod
    fp_declared A ht
  unfold RCorr K_RecoveryCorr RecoveryCorr
  fp_declared A hm

theorem ROW_noise : Module.Declared ROW (Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint) := by
  unfold ROW K_BUUOWMod
  fp_declared A hm

end
end MLKEM.Security.Specification.FO_UU

namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt Security.Specification.Rq Models.Gaudi

variable [p : Models.Gaudi.Params] [Keccak]

-- Use these rules only when instantiating the seven generator trials.
namespace TrialSeparation
attribute [scoped instance]
  FO_UU.ROWq_noise FO_UU.ROWq_declared
  FO_UU.ROW_noise FO_UU.ROW_declared
  FO_UU.RCorr_noise FO_UU.RCorr_declared
  FO_UU.RCI_noise FO_UU.RCI_declared
  FO_UU.RC_noise FO_UU.RC_declared
  FO_UU.RIND_noise FO_UU.RIND_declared
  FO_UU.ROWLq_noise FO_UU.ROWLq_declared

/-- A correctness game also owns the two noise variables. Its reduction
therefore satisfies the smaller exclusion used by a generator trial. -/
scoped instance (priority := 900) coins {M : Type 1} [IsModule M] {B : M} {slots : String}
    [d : Module.Declared B (coinState slots ⊔
      (@MLWE_PKE_Hash.CB.n1 AlgR _ slots).footprint ⊔
      (@MLWE_PKE_Hash.CB.n2 AlgR _ slots).footprint)] :
    Module.Declared B (coinState slots) :=
  ⟨d.finite, d.restr.trans (Footprint.compl_antimono (le_sup_left.trans le_sup_left))⟩

end TrialSeparation

end MLKEM.Security.Specification.Formosa
