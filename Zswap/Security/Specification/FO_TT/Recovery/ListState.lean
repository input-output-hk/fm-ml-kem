import Zswap.Security.Specification.Gaudi.ExplicitFootprint
import Zswap.Security.Specification.FO_TT.Recovery.ChallengeQuery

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

@[fp_bound] theorem fvP_BasePKE : FVP.fvP BasePKE ≤ ⊥ := by fp_module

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
@[fp_bound] theorem fvP_AdvOW : FVP.fvP AdvOW ≤
    (O_AdvOW.pk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔ (RO.RO.m.footprint ⊔ (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint))))) := by
  fp_module_using [fvP_AdvH, fvP_AdvV] (Lens.pair O_AdvOW.pk (Lens.pair PKEROM.OW_PCVA.cc (Lens.pair RO.RO.m (Lens.pair CountO.c_h (Lens.pair CountO.c_cvo CountO.c_pco)))))

-- Check the inlined adversary and the counted oracle callbacks.
set_option maxHeartbeats 600000 in
@[fp_bound] theorem fvP_AdvOWL_query : FVP.fvP AdvOWL_query ≤
    (O_AdvOW.pk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔ (RO.RO.m.footprint ⊔ (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint))))) := by
  fp_module_using [fvP_AdvH, fvP_AdvV] (Lens.pair O_AdvOW.pk (Lens.pair PKEROM.OW_PCVA.cc (Lens.pair RO.RO.m (Lens.pair CountO.c_h (Lens.pair CountO.c_cvo CountO.c_pco)))))

attribute [local ec_random] randd_ll

theorem Adv_find_ll
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) : islossless A(AdvH,AdvV).find := by
  apply @A_ll _ ⟨by fp_finite,by fp_disjoint⟩ _ ⟨by fp_finite,by fp_disjoint⟩
  all_goals islossless

theorem AdvOWL_ll (hn : 0 < qH + qP)
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) : islossless AdvOWL_query(A).find := by
  have ha := Adv_find_ll A_ll
  have hr := dinter_ll 0 (qH + qP - 1) (by omega)
  islossless
  all_goals assumption

end
end Zswap.Security.Specification.FO_TT
