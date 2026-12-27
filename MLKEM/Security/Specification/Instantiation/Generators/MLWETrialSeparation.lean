import MLKEM.Security.Specification.Instantiation.Generators.MLWETrials

/-! The seven concrete adversaries must leave the noise PRF and RF private.
ROWq occurs only in the premises of the source theorem. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC MLKEM.Security.Specification.Formosa
open scoped Classical

uu_variables

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

section
declare module A <: KEMROM.CCA_ADV {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu,
  -KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar, -KEMROM.CCA.sk, -KEMROM.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.FRO.m, -RO2.RO.m} with glob RA

variable [hu : RestrictedRegion RA uuState]
  [ht : RestrictedRegion RA ttState]

variable [hm : RestrictedRegion RA ({Lens.globalVarName Noise.RF.m} ∪ {Lens.globalVarName Noise.PRF.k})]
variable [Countable ciphertext]
attribute [local instance] adapter_declared

noncomputable abbrev ROWq : T.Base.CORR_ADV :=
  T.Base.BOWp(T.BasePKE,T.AdvOW_query(K_BUUOWMod))

section
variable (slots : String) {n : ℕ} {R seed : Type} [Inhabited R] [Inhabited seed]

variable [hc : RestrictedRegion RA corrCoins(n, R, seed, slots)]
include hc
theorem ROWq_declared : Module.Declared ROWq corrCoins(n, R, seed, slots) := by
  unfold ROWq K_BUUOWMod
  fp_disjoint

end

-- The seven reductions share a region disjoint from the noise oracles.
set_option maxHeartbeats 1600000
include hm
local notation "trialGlobals" => (RA ∪ adapterGlobals ∪ owGlobals ∪ ttState)
local notation "noiseGlobals" => ({Lens.globalVarName Noise.RF.m} ∪ {Lens.globalVarName Noise.PRF.k})

theorem trial_noise : RestrictedRegion trialGlobals noiseGlobals := by fp_disjoint

theorem ROWq_noise : Module.Declared ROWq noiseGlobals := by
  unfold ROWq K_BUUOWMod
  exact declared_of_region trialGlobals (r := trial_noise)

theorem RIND_noise : Module.Declared RIND noiseGlobals := by
  unfold RIND K_BUUOWMod
  exact declared_of_region trialGlobals (r := trial_noise)

theorem ROWLq_noise : Module.Declared ROWLq noiseGlobals := by
  unfold ROWLq K_BUUOWMod
  exact declared_of_region trialGlobals (r := trial_noise)

theorem RC_noise : Module.Declared RC noiseGlobals := by
  unfold RC K_BUUC
  exact declared_of_region trialGlobals (r := trial_noise)

theorem RCI_noise : Module.Declared RCI noiseGlobals := by
  unfold RCI K_BUUCI
  exact declared_of_region trialGlobals (r := trial_noise)

theorem RCorr_noise : Module.Declared RCorr noiseGlobals := by
  unfold RCorr K_RecoveryCorr RecoveryCorr RecoveryAdversary
  exact declared_of_region trialGlobals (r := trial_noise)

theorem ROW_noise : Module.Declared ROW noiseGlobals := by
  unfold ROW K_BUUOWMod
  exact declared_of_region trialGlobals (r := trial_noise)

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
    [d : Module.Declared B (coinState slots ∪
      {Lens.globalVarName (@MLWE_PKE_Hash.CB.n1 AlgR _ slots)} ∪
      {Lens.globalVarName (@MLWE_PKE_Hash.CB.n2 AlgR _ slots)})] :
    Module.Declared B (coinState slots) :=
  by fp_disjoint

end TrialSeparation

end MLKEM.Security.Specification.Formosa
