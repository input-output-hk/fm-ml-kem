import Zswap.Security.Specification.FO_TT.Correctness.QueryB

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
  -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad} with glob RA

/-- FO_TT.ec, lines 494–631. After the guessed position is reached
the adversary can return different messages, but the prefix of logged
messages through that position and their oracle values stay identical. -/
theorem Corr_Adv_queryB (j : ℤ)
    (A_count : ∀ (O <: RO.RO_T {-RA, -CO1.pk, -CO1.sk, -CO1.i, -CO1.bad, -CO1.queried, -CO1.counter}),
      hoare[ A(CO1(O)).find : §CO1.counter = 0 ==> §CO1.counter ≤ qHC ])
    (A_ll : ∀ (H0 <: Hash {-RA}), islossless H0.get → islossless A(H0).find) :
    equiv[ A(CO1(RO.RO.asRO)).find (pk,sk) ~ A(CO1(RO.RO.asRO)).find (pk,sk) :
      §CO1.i{2} = j ∧ ={pk,sk} ∧ ={glob A} ∧ ={RO.RO.m, CO1.counter, CO1.pk, CO1.sk, CO1.queried} ∧
        (0 ≤ §CO1.i{2} ∧ §CO1.i{2} ≤ qHC) ∧ §CO1.bad{2} = false ∧
        §CO1.i{1} = -1 ∧ §CO1.queried{1} = [] ∧ §RO.RO.m{1} = FMap.empty ∧ §CO1.counter{1} = 0 ==>
      §CO1.i{2} = j ∧ ={CO1.pk, CO1.sk} ∧
        (((§CO1.queried{1}).length : ℤ) ≤ §CO1.i{2} ↔ ((§CO1.queried{2}).length : ℤ) ≤ §CO1.i{2}) ∧
        (0 ≤ §CO1.i{2} ∧ §CO1.i{2} ≤ qHC) ∧ §CO1.i{1} = -1 ∧
        (§CO1.queried{1}).take (§CO1.i{2} + 1).toNat = (§CO1.queried{2}).take (§CO1.i{2} + 1).toNat ∧
        (§CO1.queried{1}).Nodup ∧ (§CO1.queried{2}).Nodup ∧
        ((§CO1.queried{1}).length : ℤ) ≤ qHC ∧ ((§CO1.queried{2}).length : ℤ) ≤ qHC ∧
        (∀ x, x ∈ §CO1.queried{1} ↔ FMap.dom §RO.RO.m{1} x) ∧
        (∀ x, x ∈ §CO1.queried{2} ↔ FMap.dom §RO.RO.m{2} x) ∧
        (∀ x ∈ (§CO1.queried{2}).take (§CO1.i{2} + 1).toNat,
          FMap.get §RO.RO.m{1} x = FMap.get §RO.RO.m{2} x) ∧
        (((§CO1.queried{2}).length : ℤ) ≤ §CO1.i{2} → ={res}) ] := by
  -- EC: conseq (: ... ==> ...) (A_count (<:RO.RO)) (A_count (<:RO.RO)).
  have H := @A_count RO.RO.asRO ⟨by fp_finite, by fp_disjoint⟩
  refine prhlProc_conseq (prhlProc_and_hoare_right
    (prhlProc_and_hoare_left (queryB_inv j A_ll) H) H) ?_ ?_
  · rintro a g b f ⟨hj,hab,hA,he,⟨lo,hi⟩,good,idx,hl,hm,hc⟩
    refine ⟨⟨⟨hab,hA,by simp [good],he,idx,hj,?_⟩,hc⟩,he.2.1.symm.trans hc⟩
    -- EC: smt(mem_empty).
    rw [hl,hm,hc]
    exact ⟨by simp [LogOK,FMap.mem_empty],lo,hi,by simpa using lo⟩
  · rintro a g b f ⟨⟨h,hc⟩,hc'⟩
    split at h
    · rcases h with ⟨keys,idx,hj,ok,ok',lo,hi,gt,gt',eq,look⟩
      exact ⟨hj,keys, by omega, ⟨lo,hi⟩, idx, eq, ok.2.1, ok'.2.1, le_trans ok.1 hc,
        le_trans ok'.1 hc', ok.2.2, ok'.2.2, look, fun le => False.elim (not_le.mpr gt' le)⟩
    · rcases h with ⟨res,⟨hm,_,hp,hs,hl⟩,idx,hj,ok,lo,hi,_⟩
      rw [← hl,← hm]
      exact ⟨hj,⟨hp,hs⟩,Iff.rfl,⟨lo,hi⟩,idx,rfl,ok.2.1,ok.2.1,le_trans ok.1 hc,
        le_trans ok.1 hc,ok.2.2,ok.2.2,fun _ _ => rfl,fun _ => res⟩

end
end Zswap.Security.Specification.FO_TT
