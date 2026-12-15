import MLKEM.Security.Specification.Gaudi.ExtendGlob
import MLKEM.Security.Specification.FO_TT.ReductionCount
import MLKEM.Security.Specification.FO_TT.ReductionState
import MLKEM.Security.Specification.FO_TT.Correctness.Correctness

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


section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc, -Orclb1.bad, -H_bad_.c,
  -CO1.pk, -CO1.sk, -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad} with glob RA


variable [Countable ciphertext]
variable [Countable randomness] [Countable pkey] [Countable skey]

attribute [local ec_random] dplaintext_ll randd_ll

theorem AdvCorr_correctness (mem : VariableAssignment)
    (counts : qH + qP + 1 = qHC)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ])
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ PKEROM.Correctness_Adv(RO.RO.asRO,TT,AdvCorr).main () @ &mem : §res ] ≤
    ((qH + qP + 2 : ℤ) : ℝ) *
      Pr[ Base.Correctness_Adv(BasePKE,B(AdvCorr,RO.RO.asRO)).main () @ &mem : §res ] := by
  rw [show ((qH + qP + 2 : ℤ) : ℝ) = (qHC : ℝ) + 1 by rw [← counts]; push_cast; ring]
  -- EC: move: (correctness (AdvCorr(A)) &m qhc_small _ _).
  have h : Footprint.Restricted RA (RO.RO.m.footprint ⊔ RO.FRO.m.footprint ⊔ CO1.pk.footprint ⊔ CO1.sk.footprint ⊔
      CO1.counter.footprint ⊔ CO1.i.footprint ⊔ CO1.queried.footprint ⊔ CO1.bad.footprint) := inferInstance
  letI hGlob : Module.ECGlob AdvCorr (RA ⊔
      (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
        (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ (Gm.bad_corr.footprint ⊔ (Gm.log.footprint ⊔
          (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint))))))))) :=
    extendGlob A AdvCorr (by fp_finite) fvP_AdvCorr
  letI hR : Footprint.Restricted (RA ⊔
      (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
        (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ (Gm.bad_corr.footprint ⊔ (Gm.log.footprint ⊔
          (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint))))))))) (RO.RO.m.footprint ⊔ RO.FRO.m.footprint ⊔ CO1.pk.footprint ⊔ CO1.sk.footprint ⊔
      CO1.counter.footprint ⊔ CO1.i.footprint ⊔ CO1.queried.footprint ⊔ CO1.bad.footprint) :=
    ⟨h.finite.sup (by fp_finite), sup_le h.restr (by fp_disjoint)⟩
  letI : Module.Declared AdvCorr (RO.RO.m.footprint ⊔ RO.FRO.m.footprint ⊔ CO1.pk.footprint ⊔ CO1.sk.footprint ⊔
      CO1.counter.footprint ⊔ CO1.i.footprint ⊔ CO1.queried.footprint ⊔ CO1.bad.footprint) :=
    ⟨hGlob.finite,hGlob.le.trans hR.restr⟩
  refine correctness AdvCorr (RA := RA ⊔
      (PKEROM.OW_PCVA.sk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔
        (Gm.m.footprint ⊔ (Gm.r.footprint ⊔ (Gm.bad_corr.footprint ⊔ (Gm.log.footprint ⊔
          (CountO.c_h.footprint ⊔ (CountO.c_cvo.footprint ⊔ CountO.c_pco.footprint))))))))) mem small ?_ ?_
  · -- EC: move => RO; proc;wp. call (corr_red_count RO).
    intro O _
    exact @AdvCorr_count _ _ _ _ _ _ _ _ _ _ _ _ cloneName params A
      ⟨by fp_finite,by fp_disjoint⟩ RA _ (by infer_instance) O ⟨by fp_finite,by fp_disjoint⟩ _ counts A_count
  · -- EC: move => H0 H0_ll;proc;inline *;wp. by call(_: true); islossless.
    intro H0 _ hll
    islossless
    all_goals try assumption
    apply @A_ll _ ⟨by fp_finite,by fp_disjoint⟩ _ ⟨by fp_finite,by fp_disjoint⟩
    all_goals islossless
    all_goals assumption

/-- FO_TT.ec 2005–2042. One-wayness with plaintext and ciphertext
validity oracles reduces to two base recovery games, base correctness
and the spread term. -/
theorem conclusion (mem : VariableAssignment) (gamma : ℝ)
    (counts : qH + qP + 1 = qHC)
    (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (gs : gamma_spread_ok gamma)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ])
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ Base.OW_CPA(BasePKE,AdvOW(A)).main () @ &mem : §res ] +
      ((qH + qP : ℤ) : ℝ) * Pr[ Base.OW_CPA(BasePKE,AdvOW_query(A)).main () @ &mem : §res ] +
      ((qH + qP + 2 : ℤ) : ℝ) *
        Pr[ Base.Correctness_Adv(BasePKE,B(AdvCorr,RO.RO.asRO)).main () @ &mem : §res ] +
      (qV : ℝ) * gamma := by
  -- EC: move: (pre_conclusion &m gamma_spread gs_ok A_count A_ll).
  refine (pre_conclusion mem gamma gs A_count A_ll).trans (add_le_add_left ?_ _)
  apply add_le_add_right
  exact AdvCorr_correctness mem counts small A_count A_ll

end
end MLKEM.Security.Specification.FO_TT
