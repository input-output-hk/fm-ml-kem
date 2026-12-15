import Zswap.Security.Specification.FO_TT.Reencryption.ReencryptLog
import Zswap.Security.Specification.FO_TT.Reencryption.ReencryptBound
import Zswap.Security.Specification.FO_TT.PreConclusion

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


section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -CO1.pk, -CO1.sk,
  -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad}


-- The correctness reduction adds nine private game variables to A.
set_option maxHeartbeats 1300000 in
@[fp_bound] theorem fvP_AdvCorr : FVP.fvP AdvCorr ≤ FVP.fvP A ⊔
    (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
        (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ (Gm.bad_corr.footprint ⊔ (Gm.log.footprint ⊔
          (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint)))))))) := by
  fp_module (Lens.pair PKEROM.OW_PCVA.sk (Lens.pair PKEROM.OW_PCVA.cc
    (Lens.pair Gm.m (Lens.pair Gm.r (Lens.pair Gm.bad_corr (Lens.pair Gm.log
      (Lens.pair CountO.c_h (Lens.pair CountO.c_cvo CountO.c_pco))))))))

instance AdvCorr_glob : Module.ECGlob AdvCorr ((FVP.fvP A).glob ⊔
    (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
        (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ (Gm.bad_corr.footprint ⊔ (Gm.log.footprint ⊔
          (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint))))))))) := by
  refine ⟨by fp_finite, fvP_AdvCorr.trans (sup_le_sup_right (Footprint.le_glob _) _), ?_⟩
  exact ⟨FVP.fvP A ⊔ (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
        (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ (Gm.bad_corr.footprint ⊔ (Gm.log.footprint ⊔
          (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint)))))))), by fp_finite,
    sup_le (Footprint.glob_mono le_sup_left) (Footprint.le_glob_of_le le_sup_right)⟩

end
end Zswap.Security.Specification.FO_TT
