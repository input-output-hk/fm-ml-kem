import MLKEM.Security.Specification.Gaudi.ExplicitFootprint
import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeQuery

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))

@[fp_bound] theorem fvP_BasePKE : FVP.fvP BasePKE ≤ ⊥ := by fp_module

theorem BasePKE_glob : (FVP.fvP BasePKE).glob = ⊥ := by
  have hf : (FVP.fvP BasePKE).FinitelySupported :=
    Footprint.FinitelySupported.mono fvP_BasePKE (by fp_finite)
  have h := Footprint.le_compl_glob_symm (G := ⊥ᶜ) hf (fvP_BasePKE.trans bot_le)
  have hb := (Footprint.le_compl_comm _ _).mp h
  rw [Footprint.compl_compl] at hb
  exact le_antisymm hb bot_le

local notation "recoveryState" =>
  O_AdvOW.pk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
    (RO.RO.m.footprint ⊔ (CountO.c_h.footprint ⊔
      (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint))))

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc, -Orclb1.bad, -H_bad_.c,
  -Base.OWL_CPA.pk, -Base.OWL_CPA.sk, -Base.OWL_CPA.m, -Base.OWL_CPA.cc, -Base.OWL_CPA.l,
  -Base.OWvsIND.Bowl.m0, -Base.OWvsIND.Bowl.m1, -Base.OWvsIND.Bowl.pk, -Base.OWvsIND.Bowl.l,
  -Base.BOWp.m''} with glob RA

variable [Countable ciphertext]

-- Check the inlined adversary and the counted oracle callbacks.
set_option maxHeartbeats 600000 in
@[fp_bound] theorem fvP_AdvOW : FVP.fvP AdvOW ≤ recoveryState := by
  fp_module_using [fvP_AdvH, fvP_AdvV] (Lens.pair O_AdvOW.pk (Lens.pair PKEROM.OW_PCVA.cc (Lens.pair RO.RO.m (Lens.pair CountO.c_h (Lens.pair CountO.c_cvo CountO.c_pco)))))

-- Check the inlined adversary and the counted oracle callbacks.
set_option maxHeartbeats 600000 in
@[fp_bound] theorem fvP_AdvOWL_query : FVP.fvP AdvOWL_query ≤ recoveryState := by
  fp_module_using [fvP_AdvH, fvP_AdvV] (Lens.pair O_AdvOW.pk (Lens.pair PKEROM.OW_PCVA.cc (Lens.pair RO.RO.m (Lens.pair CountO.c_h (Lens.pair CountO.c_cvo CountO.c_pco)))))

attribute [local ec_random] randd_ll

theorem Adv_find_ll
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) : islossless A(AdvH,AdvV).find := by
  apply A_ll((_), (_))
  all_goals islossless

theorem AdvOWL_ll (hn : 0 < qH + qP)
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) : islossless AdvOWL_query(A).find := by
  have ha := Adv_find_ll A_ll
  have hr := dinter_ll 0 (qH + qP - 1) (by omega)
  islossless
  all_goals assumption

end

/-! Both OWvsIND lemmas exclude the base scheme and the same game variables.
The scheme has no state. The two reductions use the same six globals. -/
namespace Recovery

scoped instance (priority := high) baseJoin (R : Footprint VariableAssignment) :
    Footprint.JoinLe (FVP.fvP BasePKE).glob R :=
  ⟨by rw [BasePKE_glob]; exact bot_le⟩

scoped instance : Module.GlobBound BasePKE ⊥ :=
  ⟨fvP_BasePKE, by fp_finite⟩

scoped instance [Countable ciphertext] : Module.GlobBound AdvOW recoveryState :=
  ⟨fvP_AdvOW, Footprint.FinitelySupported.mono fvP_AdvOW (by fp_finite)⟩

scoped instance [Countable ciphertext] : Module.GlobBound AdvOWL_query recoveryState :=
  ⟨fvP_AdvOWL_query, Footprint.FinitelySupported.mono fvP_AdvOWL_query (by fp_finite)⟩

end Recovery

end MLKEM.Security.Specification.FO_TT
