import Zswap.Security.Specification.FO_TT.Correctness.LazyOracle
import Zswap.Security.Specification.FO_TT.Correctness.QueryInvariant
import GaudisCrypt.Logic.ECProcInv

import Zswap.Security.Specification.Gaudi.ConseqHoare

/-! FO_TT.ec, lines 326–389. Correctness adversary against the lazy oracle. -/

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
declare module A <: PKEROM.CORR_ADV {-RO.RO.m, -RO.FRO.m, -CO1.pk, -CO1.sk,
  -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad}

theorem queryA_inv :
    equiv[ A(CO1(RO.LRO)).find (pk,sk) ~ A(CO1(RO.LRO)).find (pk,sk) :
      ={pk,sk} ∧ ={glob A} ∧ ={RO.RO.m, CO1.counter, CO1.i, CO1.queried, CO1.bad, CO1.pk, CO1.sk} ∧
        QueryInv §RO.RO.m{1} §CO1.queried{1} §CO1.i{1} §CO1.counter{1} ==>
      ={res} ∧ ={glob A} ∧ ={RO.RO.m, CO1.counter, CO1.i, CO1.queried, CO1.bad, CO1.pk, CO1.sk} ∧
        QueryInv §RO.RO.m{1} §CO1.queried{1} §CO1.i{1} §CO1.counter{1} ] := by
  -- EC: proc ( ={RO.RO.m, glob CO1} /\ ... ).
  equiv_proc (={RO.RO.m, CO1.counter, CO1.i, CO1.queried, CO1.bad, CO1.pk, CO1.sk} ∧
    QueryInv §RO.RO.m{1} §CO1.queried{1} §CO1.i{1} §CO1.counter{1})
  -- EC: proc;inline *; sp;wp. if;1:by auto.
  equiv_proc
  stmt_inline*; stmt_sp; stmt_wp
  stmt_if
  · ec_auto
  · -- EC: if; 1:by auto. The query is fresh.
    stmt_if
    · ec_auto
    · ec_auto; ec_prep
      exact QueryInv.record (by assumption) (by assumption)
    · ec_auto; ec_prep
      split
      · exact QueryInv.record_store (by assumption) (by assumption) (by assumption) _
      · exact QueryInv.record (by assumption) (by assumption)
  · -- EC: if; 1:by auto. Repeat of a logged message.
    stmt_if
    · ec_auto
    · ec_auto; ec_prep
      split
      · apply QueryInv.store (QueryInv.tick (by assumption)) (by simp_all)
        rw [← QueryInv.find_eq_idxOf]; assumption
      · exact QueryInv.tick (by assumption)
    · ec_auto; ec_prep
      exact QueryInv.tick (by assumption)

@[fp_bound] theorem fvP_LRO : FVP.fvP RO.LRO ≤ RO.RO.m.footprint := by
  fp_module RO.RO.m

/-- EC's Corr_Adv_queryA. The stronger invariant bounds the list length by
the counter at every step. The Hoare triple supplies the final bound. -/
theorem Corr_Adv_queryA
    (A_count : ∀ (O <: RO.RO_T {-A, -CO1.pk, -CO1.sk, -CO1.i, -CO1.bad, -CO1.queried, -CO1.counter}),
      hoare[ A(CO1(O)).find : §CO1.counter = 0 ==> §CO1.counter ≤ qHC ])
    (_A_ll : ∀ (H0 <: Hash {-A}), islossless H0.get → islossless A(H0).find) :
    equiv[ A(CO1(RO.LRO)).find (pk,sk) ~ A(CO1(RO.LRO)).find (pk,sk) :
      ={pk,sk} ∧ ={glob A} ∧ ={RO.RO.m, CO1.counter, CO1.i, CO1.queried, CO1.bad, CO1.pk, CO1.sk} ∧
        §CO1.counter{1} = 0 ∧ §RO.RO.m{1} = FMap.empty ∧ §CO1.queried{1} = [] ==>
      ={res} ∧ ={glob A} ∧ ={RO.RO.m, CO1.counter, CO1.i, CO1.queried, CO1.bad, CO1.pk, CO1.sk} ∧
        §CO1.counter{1} ≤ qHC ∧ (§CO1.queried{1}).length ≤ qHC ∧
        (§CO1.queried{1}).Nodup ∧
        ((0 ≤ §CO1.i{1} ∧ §CO1.i{1} < ((§CO1.queried{1}).length : ℤ)) →
          nth default §CO1.queried{1} §CO1.i{1} ∈ §CO1.queried{1} ∧
          ¬ FMap.dom §RO.RO.m{1} (nth default §CO1.queried{1} §CO1.i{1})) ∧
        (¬(0 ≤ §CO1.i{1} ∧ §CO1.i{1} < ((§CO1.queried{1}).length : ℤ)) →
          ∀ x, FMap.dom §RO.RO.m{1} x → x ∈ §CO1.queried{1}) ] := by
  -- EC: conseq (: ... ==> ...) (A_count (<:RO.LRO)) => />.
  have H := @A_count RO.LRO ⟨by fp_finite, by fp_disjoint⟩
  refine prhlProc_conseq (prhlProc_and_hoare_left queryA_inv H) ?_ ?_
  · rintro a g b f ⟨hab,hA,he,hc,hm,hl⟩
    refine ⟨⟨hab,hA,he,?_⟩, hc⟩
    rw [hm, hl, hc]
    exact QueryInv.init _
  · rintro a g b f ⟨⟨hab,hA,he,inv⟩,hc⟩
    exact ⟨hab,hA,he,hc,le_trans inv.1 hc, inv.2.1, inv.selected, fun _ x hx => (inv.2.2 x hx).1⟩

end
end Zswap.Security.Specification.FO_TT
