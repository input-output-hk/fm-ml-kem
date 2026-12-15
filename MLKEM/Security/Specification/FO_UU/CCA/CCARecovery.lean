import MLKEM.Security.Specification.FO_UU.FO_UU
import GaudisCrypt.Logic.PHoareExact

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

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll randd_ll

/-! FO_UU.ec 1491–1496, 1557–1561. Prove the two recovery bounds
together for any adversary with these budgets. The source instantiates
them immediately with BUUOWMod. The validity budget is zero, so the
trivial spread bound contributes zero in both conclusions. -/

section
declare module B <: T.PKEROM.PCVA_ADV {
  -T.RO.RO.m, -T.RO.FRO.m, -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -T.CountO.c_h,
  -T.CountO.c_cvo, -T.CountO.c_pco, -T.Gm.m, -T.Gm.r, -T.Gm.log, -T.Gm.bad_corr,
  -T.Hybrid0.Count.c, -T.Hybrid0.HybOrcl.l, -T.Hybrid0.HybOrcl.l0, -T.O_AdvOW.pk,
  -T.Base.OW_CPA.pk, -T.Base.OW_CPA.sk, -T.Base.OW_CPA.m, -T.Base.OW_CPA.m', -T.Base.OW_CPA.cc,
  -T.Orclb1.bad, -T.H_bad_.c, -T.Base.OWL_CPA.pk, -T.Base.OWL_CPA.sk, -T.Base.OWL_CPA.m,
  -T.Base.OWL_CPA.cc, -T.Base.OWL_CPA.l, -T.Base.OWvsIND.Bowl.m0, -T.Base.OWvsIND.Bowl.m1,
  -T.Base.OWvsIND.Bowl.pk, -T.Base.OWvsIND.Bowl.l, -T.Base.BOWp.m'', -T.CO1.pk, -T.CO1.sk,
  -T.CO1.counter, -T.CO1.i, -T.CO1.queried, -T.CO1.bad} with glob RB
variable [Countable ciphertext] [Countable randomness] [Countable pkey] [Countable skey]

-- Resolve the nested clone's module restrictions for both source bounds.
theorem recovery_to_base (mem : VariableAssignment)
    (qh : qH = qHT + qHU + 1) (v0 : qV = 0) (p0 : qP = 0)
    (hc : qH + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (B_count : ∀ (O <: T.Hash {-T.CountO.c_h,-T.CountO.c_cvo,-T.CountO.c_pco,-RB}),
      ∀ (V <: T.PKEROM.VA_ORC {-T.CountO.c_h,-T.CountO.c_cvo,-T.CountO.c_pco,-RB}),
      hoare[ B(T.CountH(O),T.CountO(V)).find :
        §T.CountO.c_h = 0 ∧ §T.CountO.c_cvo = 0 ∧ §T.CountO.c_pco = 0 ==>
        §T.CountO.c_h ≤ qH ∧ §T.CountO.c_cvo ≤ qV ∧ §T.CountO.c_pco ≤ qP ])
    (B_ll : ∀ (O <: T.Hash {-RB}), ∀ (V <: T.PKEROM.VA_ORC {-RB}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless B(O,V).find) :
    (Pr[ T.PKEROM.OW_PCVA(T.RO.LRO,T.TT,B).main () @ &mem : §res ] ≤
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B((T.AdvCorr B),T.RO.RO.asRO)).main () @ &mem : §res ] +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(B))).main () @ &mem : §res ] +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(B)))).main () @ &mem : §res ] - 1/2| +
      ((qHT + qHU + 1 : ℤ) : ℝ) *
        Pr[ T.Base.OW_CPA(T.BasePKE,T.AdvOW_query(B)).main () @ &mem : §res ] +
      2 * T.Base.eps_msg) ∧
    (Pr[ T.PKEROM.OW_PCVA(T.RO.LRO,T.TT,B).main () @ &mem : §res ] ≤
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.Base.OWvsIND.BL(T.AdvOW(B)))).main () @ &mem : §res ] - 1/2| +
      2 * |Pr[ T.Base.CPA(T.BasePKE,T.Base.OWvsIND.Bowl(T.AdvOWL_query(B))).main () @ &mem : §res ] - 1/2| +
      Pr[ T.Base.Correctness_Adv(T.BasePKE,T.Base.BOWp(T.BasePKE,T.AdvOW(B))).main () @ &mem : §res ] +
      ((qHT + qHU + 3 : ℤ) : ℝ) *
        Pr[ T.Base.Correctness_Adv(T.BasePKE,T.B((T.AdvCorr B),T.RO.RO.asRO)).main () @ &mem : §res ] +
      2 * ((qHT + qHU + 2 : ℤ) : ℝ) * T.Base.eps_msg) := by
  -- EC: have owcca := Top.TT.conclusion ... &m 1%r _ qhcb _ _ _.
  have gs : T.gamma_spread_ok 1 := fun _ _ _ _ _ => le1_mu _ _
  have cnt : qH + qP + 1 = qHC := by omega
  -- EC: have owcca := Top.TT.conclusion_cpa (BUUOWMod(A)) &m 1%r _ qhcb _ _ _.
  have tight := T.conclusion_cpa B (RA := RB) mem 1 cnt small gs B_count B_ll
  have loose := @T.conclusion _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params B
    ⟨by fp_finite,by fp_disjoint⟩ RB _
    ⟨(inferInstance : Footprint.Restricted RB T.RO.RO.m.footprint).finite,by fp_disjoint⟩
    _ _ _ _ mem 1 cnt small gs B_count B_ll
  -- EC: have ow2ind := OWvsIND.ow_ind BasePKE(AdvOW(BUUOWMod(A))) &m _ _ _ _.
  have ha : islossless T.AdvOW(B).find := by
    have := @T.Adv_find_ll _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params B
      ⟨by fp_finite,by fp_disjoint⟩ RB _
      ⟨(inferInstance : Footprint.Restricted RB T.RO.RO.m.footprint).finite,by fp_disjoint⟩ _ B_ll
    islossless
    all_goals assumption
  have ow := @T.Base.OWvsIND.ow_ind _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cloneName params
    T.BasePKE ⟨by fp_finite,by fp_disjoint⟩ (T.AdvOW(B))
      ⟨by fp_finite, by
        rw [T.BasePKE_glob, bot_sup_eq]
        exact (FVP.fvP_app T.AdvOW B).trans
          (sup_le (T.fvP_AdvOW.trans (by fp_disjoint)) (by fp_disjoint))⟩
    mem (by simpa only [T.BasePKE, FO_TT.BasePKE, T.Base.Scheme.kg,
      FO_TT.Base.Scheme.kg, PKE.Scheme.kg.mk_simp] using T.BasePKE_kg_ll)
    (by simpa only [T.BasePKE, FO_TT.BasePKE, T.Base.Scheme.enc,
      FO_TT.Base.Scheme.enc, PKE.Scheme.enc.mk_simp] using T.BasePKE_enc_ll)
    (by simpa only [T.BasePKE, FO_TT.BasePKE, T.Base.Scheme.dec,
      FO_TT.Base.Scheme.dec, PKE.Scheme.dec.mk_simp] using T.BasePKE_dec_ll) ha
  -- EC: rewrite qv0 /= in owcca.
  change T.qH = _ at qh
  change T.qV = _ at v0
  change T.qP = _ at p0
  rw [qh,p0,v0] at tight loose
  push_cast at tight loose ⊢
  constructor
  · linarith only [loose,ow]
  · linarith only [tight]

end
end MLKEM.Security.Specification.FO_UU
