import MLKEM.Security.Specification.FO_TT.Correctness.MoveToBase

import MLKEM.Security.Specification.FO_TT.Correctness.EagerInvariant
import GaudisCrypt.Logic.PHoareConseqProc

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
declare module A <: PKEROM.CORR_ADV {-RO.RO.m, -RO.FRO.m, -CO1.pk, -CO1.sk,
  -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad} with glob RA

-- Split the abstract call into the coupled query and both one-sided preservation proofs.
set_option maxHeartbeats 600000 in
/-- Before the guess both executions agree. Once the selected index is
reached, they may differ but the first i+1 messages and their replies agree. -/
theorem queryB_inv (j : ℤ)
    (A_ll : ∀ (H0 <: Hash {-RA}), islossless H0.get → islossless A(H0).find) :
    equiv[ A(CO1(RO.RO.asRO)).find (pk,sk) ~ A(CO1(RO.RO.asRO)).find (pk,sk) :
      ={pk,sk} ∧ ={glob A} ∧ ¬ §CO1.bad{2} ∧ ={RO.RO.m, CO1.counter, CO1.pk, CO1.sk, CO1.queried} ∧
      §CO1.i{1} = -1 ∧ §CO1.i{2} = j ∧ Before §RO.RO.m{1} §CO1.queried{1} §CO1.counter{1} §CO1.i{2} qHC ==>
      if §CO1.bad{2} then ={CO1.pk, CO1.sk} ∧ §CO1.i{1} = -1 ∧ §CO1.i{2} = j ∧
      After §RO.RO.m{1} §RO.RO.m{2} §CO1.queried{1} §CO1.queried{2}
        §CO1.counter{1} §CO1.counter{2} §CO1.i{2} qHC
      else ={res} ∧ ={RO.RO.m, CO1.counter, CO1.pk, CO1.sk, CO1.queried} ∧
      §CO1.i{1} = -1 ∧ §CO1.i{2} = j ∧ Before §RO.RO.m{1} §CO1.queried{1} §CO1.counter{1} §CO1.i{2} qHC ] := by
  -- EC: proc *. call (: CO1.bad, ... , ...).
  equiv_proc_to_stmt
  equiv_call (_ : §CO1.bad, ={RO.RO.m, CO1.counter, CO1.pk, CO1.sk, CO1.queried} ∧
      §CO1.i{1} = -1 ∧ §CO1.i{2} = j ∧ Before §RO.RO.m{1} §CO1.queried{1} §CO1.counter{1} §CO1.i{2} qHC,
    ={CO1.pk, CO1.sk} ∧ §CO1.i{1} = -1 ∧ §CO1.i{2} = j ∧
      After §RO.RO.m{1} §RO.RO.m{2} §CO1.queried{1} §CO1.queried{2}
        §CO1.counter{1} §CO1.counter{2} §CO1.i{2} qHC)
  case ll => exact A_ll
  all_goals try exact CO1_lossless
  case pre => ec_auto; ec_progress
  -- EC: (* The not bad equiv, all in synch *)
  case oracle =>
    equiv_proc; stmt_inline*; stmt_sp; stmt_wp
    stmt_if
    · ec_auto
    · stmt_rcondf{1} 1
      · intro σ; ec_auto; ec_progress
      stmt_if{2}
      all_goals stmt_sp; stmt_wp; equiv_rnd
      all_goals simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
      all_goals ec_auto; ec_prep
      · rename_i fresh h
        rw [if_pos (mt (h.1.2.2 _).mpr fresh)]
        exact h.hit fresh rfl _
      · rename_i good h diff fresh
        rw [if_neg good, if_pos (mt (h.1.2.2 _).mpr fresh)]
        exact h.record fresh diff _
    · stmt_rcondt{1} 1
      · intro σ; ec_auto; ec_progress
      stmt_rcondt{2} 1
      · intro σ; ec_auto; ec_prep
        rename_i h seen
        exact h.repeat_ne (not_not.mp seen)
      stmt_sp; stmt_wp; equiv_rnd
      simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
      ec_auto; ec_prep
      rename_i good h seen
      rw [if_neg good, if_neg (not_not.mpr ((h.1.2.2 _).mp (not_not.mp seen)))]
      exact h.tick
  -- EC: (* propagate bad right *)
  case right =>
    phoare_conseq CO1_lossless (by
      hoare_proc; stmt_inline*; stmt_sp; stmt_if
      all_goals stmt_if <;> hoare_auto <;> ec_prep
      all_goals refine ⟨by assumption, After.symm ?_⟩
      · rename_i fresh h
        rw [if_pos (mt (h.symm.1.2.2 _).mpr fresh)]
        exact h.symm.record fresh _
      · rename_i h _ fresh
        rw [if_pos (mt (h.symm.1.2.2 _).mpr fresh)]
        exact h.symm.record fresh _
      · rename_i h _ seen
        rw [if_neg (not_not.mpr ((h.symm.1.2.2 _).mp (not_not.mp seen)))]
        exact h.symm.tick
      · rename_i h _ _
        exact h.symm.tick)
  -- EC: (* propagate bad left *)
  case left =>
    intro sig n
    cases n with
    | succ n => nomatch n
    | zero =>
      intro w hw
      change hoareProc _ (CO1(RO.RO.asRO).get).procedure _
      simp only [Lens.pair]
      hoare_proc; stmt_inline*; stmt_sp; stmt_if
      all_goals stmt_if <;> hoare_auto <;> ec_prep
      · rename_i h fresh _
        rw [if_pos (mt (h.1.2.2 _).mpr fresh)]
        exact h.record fresh _
      · rename_i h seen _
        rw [if_neg (not_not.mpr ((h.1.2.2 _).mp (not_not.mp seen)))]
        exact h.tick
      · exact After.tick (by assumption)

end
end MLKEM.Security.Specification.FO_TT
