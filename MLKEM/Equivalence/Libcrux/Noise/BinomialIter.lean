import MLKEM.Equivalence.Libcrux.Noise.BinomialBits

/-! The two CBD loops step through unsigned offsets 0, 4, …, 28
and signed offsets 0, 6, 12, 18. -/

namespace MLKEM.Equivalence.Libcrux.Binomial
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

open core.iter.adapters.step_by
abbrev Items (α : Type) := StepBy (core.ops.range.Range α)
abbrev Data := Matrix.Arr I16 256#usize
abbrev iterU := core.iter.traits.iterator.IteratorRange core.iter.range.StepU32
abbrev iterI := core.iter.traits.iterator.IteratorRange core.iter.range.StepI32

def idx2 (j : Nat) : U32 := ⟨BitVec.ofNat 32 (4*j)⟩
def idx3 (j : Nat) : I32 := ⟨BitVec.ofNat 32 (6*j)⟩
def it2 (j : Nat) : Items U32 := ⟨⟨idx2 j, 32#u32⟩, 4#usize⟩
def it3 (j : Nat) : Items I32 := ⟨⟨idx3 j, 24#i32⟩, 6#usize⟩


def pos (j : Nat) : I32 := ⟨BitVec.ofNat 32 j⟩
def rng (j : Nat) : core.ops.range.Range I32 := ⟨pos j, 24#i32⟩

theorem posVal (i : Nat) (hi : i ≤ 24) : (pos i).val = (i : Int) := by
  change (BitVec.ofNat 32 i).toInt = _
  rw [BitVec.toInt_eq_toNat_of_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_ofNat]; omega

theorem nextI (i : Nat) (hi : i < 24) :
    iterI.next (rng i) = .ok (some (pos i), rng (i+1)) := by
  have cmp : core.cmp.PartialOrdI32.lt (pos i) 24#i32 = .ok true := by
    change Result.ok (decide ((pos i).val < (24#i32).val)) = _
    rw [posVal _ hi.le]; simp; omega
  have inc : core.iter.range.IScalarStep.forward_checked (pos i) 1#usize =
      .ok (some (pos (i+1))) := by
    unfold core.iter.range.IScalarStep.forward_checked
    have := posVal i hi.le
    rw [dif_pos (by scalar_tac)]
    congr 2
    rw [IScalar.eq_equiv, posVal (i+1) (by omega)]
    scalar_tac
  change core.iter.range.IteratorRange.next core.iter.range.StepI32 (rng i) = _
  unfold core.iter.range.IteratorRange.next
  simp only [core.iter.range.StepI32, core.iter.range.IScalarStep, rng, cmp, bind_ok,
    if_true, inc]

theorem skipI (m i : Nat) (h : i+m ≤ 24) : skipN iterI (rng i) m = .ok (rng (i+m)) := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih =>
    rw [skipN, nextI _ (by omega), bind_ok]
    exact (ih (i+1) (by omega)).trans (by rw [show i+1+m = i+(m+1) by omega])

theorem next3 (j : Nat) (hj : j < 4) :
    IteratorStepBy.next iterI (it3 j) = .ok (some (idx3 j), it3 (j+1)) := by
  change IteratorStepBy.next iterI ⟨rng (6*j), 6#usize⟩ = _
  unfold IteratorStepBy.next
  have nxt := nextI (6*j) (by omega)
  dsimp only at nxt ⊢
  rw [nxt, bind_ok]
  change (skipN iterI (rng (6*j+1)) 5 >>= fun r =>
    Result.ok (some (pos (6*j)), (⟨r, 6#usize⟩ : Items I32))) = _
  rw [skipI _ _ (by omega), bind_tc_ok, show 6*j+1+5 = 6*(j+1) by omega]
  rfl

theorem done3 : IteratorStepBy.next iterI (it3 4) = .ok (none, it3 4) := by
  have done : iterI.next (it3 4).iter = .ok (none, (it3 4).iter) := by
    change core.iter.range.IteratorRange.next core.iter.range.StepI32 (it3 4).iter = _
    unfold core.iter.range.IteratorRange.next
    change Aeneas.Std.bind (Result.ok false) _ = _
    rw [bind_ok]
    rfl
  rw [IteratorStepBy.next, done, bind_ok]
  rfl

theorem idxVal (j : Nat) (hj : j ≤ 8) : (idx2 j).val = 4*j := by
  change (BitVec.ofNat 32 (4*j)).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

theorem next2 (j : Nat) (hj : j < 8) :
    IteratorStepBy.next iterU (it2 j) = .ok (some (idx2 j), it2 (j+1)) := by
  have lt : (it2 j).iter.start.val = 4*j := idxVal _ hj.le
  obtain ⟨⟨o, u⟩, eq, ho, hs, he, hw⟩ := spec_imp_exists
    (IteratorStepBy.next_Range_U32_some_spec (it2 j) (by simp [it2, idxVal _ hj.le]; omega)
      (by simp [it2]) (by simp [it2, idxVal _ hj.le]; omega))
  rw [eq]
  have pos' : u.iter.start = idx2 (j+1) := by
    rw [UScalar.eq_equiv, hs, lt, idxVal _ (by omega)]
    simp [it2]; omega
  have e : u = it2 (j+1) := by
    cases u with
    | mk r w => cases r; simp only [it2] at *; congr
  rw [e, ho]
  rfl

theorem done2 : IteratorStepBy.next iterU (it2 8) = .ok (none, it2 8) := by
  have done : iterU.next (it2 8).iter = .ok (none, (it2 8).iter) := by
    change core.iter.range.IteratorRange.next core.iter.range.StepU32 (it2 8).iter = _
    unfold core.iter.range.IteratorRange.next
    change Aeneas.Std.bind (Result.ok false) _ = _
    rw [bind_ok]
    rfl
  rw [IteratorStepBy.next, done, bind_ok]
  rfl

end MLKEM.Equivalence.Libcrux.Binomial
