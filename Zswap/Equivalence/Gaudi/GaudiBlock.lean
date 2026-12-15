import Zswap.Equivalence.Gaudi.GaudiRun

/-! The sampler's inner loop consumes up to 56 triples. Acc tracks exactly
the accepted prefix, capped at 256 even if both candidates are valid
and the polynomial only has room for one more coefficient. -/

namespace Zswap.Equivalence.Gaudi
open Models.Gaudi GaudisCrypt
noncomputable section

abbrev J := localVarLens "j" Nat
abbrev K := localVarLens "k" Nat
abbrev A := localVarLens "aa" Poly
abbrev B := localVarLens "block" (Bytes 168)
abbrev C := localVarLens "cursor" State

def Acc (s : S) (xs : List Coeff) : Prop :=
  J.get s = min 256 xs.length ∧ (A.get s).toList.take (J.get s) = xs.take 256

def singleton (d : Nat) : List Coeff := if d < q then [↑d] else []

def put (s : S) (d : Nat) : S :=
  J.set (J.get s + 1) (A.set ((A.get s).setIfInBounds (J.get s) ↑d) s)

theorem putAcc {s : S} {xs : List Coeff} (h : Acc s xs) (hj : J.get s < 256)
    (d : Nat) : Acc (put s d) (xs ++ [(d : Coeff)]) := by
  obtain ⟨len, eq⟩ := h
  have l : J.get s = xs.length := by omega
  have lt : xs.length < 256 := by omega
  rw [List.take_of_length_le lt.le] at eq
  simp only [Acc, put, Lens.get_of_disjoint_set, Lens.set_get,
    Vector.toList_setIfInBounds, List.length_append, List.length_singleton]
  constructor
  · omega
  · rw [List.take_of_length_le (l := xs ++ [(d : Coeff)]) (by simp; omega), List.take_succ_eq_append_getElem
        (by rw [List.length_set, Vector.length_toList]; exact hj),
        List.take_set_of_le (le_refl _), List.getElem_set_self, eq]

def accept (s : S) (d : Nat) : S := if d < q ∧ J.get s < 256 then put s d else s

theorem acceptAcc {s : S} {xs : List Coeff} (h : Acc s xs) (d : Nat) :
    Acc (accept s d) (xs ++ singleton d) := by
  by_cases hd : d < q
  · simp only [singleton, hd, if_true, accept, true_and]
    split
    · exact putAcc h (by assumption) d
    · have hl := h.1
      have l : 256 ≤ xs.length := by omega
      exact ⟨by rw [List.length_append]; omega, by rw [List.take_append_of_le_length l]; exact h.2⟩
  · simpa [singleton, accept, hd] using h

abbrev D₁ := localVarLens "d1" Nat
abbrev D₂ := localVarLens "d2" Nat

def startPair (s : S) (v : Nat × Nat) :=
  K.set (K.get s + 3) (D₁.set v.1 (D₂.set v.2 s))

def stepPair (s : S) (v : Nat × Nat) :=
  accept (accept (startPair s v) v.1) v.2

variable [Keccak]
def outer : Stmt := right (right (right SampleNTT.sample.procedure.body))
def inner : Stmt := right (right (body outer))

theorem innerBody (s : S) (hj : J.get s < 256) :
    programDenotation (body inner) s =
      pure ((), stepPair s (candidates (B.get s) (K.get s))) := by
  simp only [inner, outer, SampleNTT.sample.procedure, right, body, seq, assign,
    iteRun, liftSet, setPair, evalLens, SubProbability.pure_bind, Lens.set_get,
    Lens.get_of_disjoint_set, skipRun, decide_eq_true_eq, Bool.and_eq_true]
  unfold stepPair accept
  simp only [startPair, Lens.get_of_disjoint_set, hj, and_true]
  split <;> simp only [SubProbability.pure_bind, Lens.get_of_disjoint_set, Lens.set_get, put]
  all_goals split <;> rfl

omit [Keccak] in
theorem pairAcc (s : S) (v : Nat × Nat) (xs : List Coeff) (h : Acc s xs) :
    let t := stepPair s v
    t.globals = s.globals ∧ B.get t = B.get s ∧ C.get t = C.get s ∧ K.get t = K.get s + 3 ∧
    Acc t (xs ++ singleton v.1 ++ singleton v.2) := by
  have ha : Acc (startPair s v) xs := by
    simpa only [Acc, startPair, Lens.get_of_disjoint_set] using h
  refine ⟨?_, ?_, ?_, ?_, acceptAcc (acceptAcc ha _) _⟩
  all_goals
    simp only [stepPair, accept, put, startPair]
    split_ifs <;> simp only [Lens.get_of_disjoint_set, globals, Lens.set_get]

def taken (b : Bytes 168) (i : Nat) : List Coeff :=
  ((List.range i).flatMap fun k =>
    let d := candidates b (3*k)
    [d.1, d.2]).filterMap fun v => if v < q then some (v : Coeff) else none

omit [Keccak] in
theorem takenSucc (b : Bytes 168) (i : Nat) :
    let v := candidates b (3*i)
    taken b (i+1) = taken b i ++ singleton v.1 ++ singleton v.2 := by
  dsimp only
  simp only [taken, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.filterMap_append, List.filterMap_cons, List.filterMap_nil, singleton]
  split_ifs <;> simp

omit [Keccak] in
theorem fullAcc (s : S) (xs ys : List Coeff) (h : Acc s xs) (hj : ¬J.get s < 256) :
    Acc s (xs ++ ys) := by
  have hl := h.1
  have l : 256 ≤ xs.length := by omega
  exact ⟨by rw [List.length_append]; omega, by rw [List.take_append_of_le_length l]; exact h.2⟩

theorem innerLoop (b : Bytes 168) (xs : List Coeff) (s : S) (i : Nat) (hi : i ≤ 56)
    (hb : B.get s = b) (hk : K.get s = 3*i) (ha : Acc s (xs ++ taken b i)) :
    ∃ t, programDenotation inner s = pure ((), t) ∧ t.globals = s.globals ∧ C.get t = C.get s ∧
      Acc t (xs ++ Models.Functional.accepted b) := by
  have guard : (guardOf inner).get s = (decide (J.get s < 256) && decide (K.get s < 168)) := rfl
  change ∃ t, loopAt inner s = _ ∧ _
  unfold loopAt
  rw [unroll, guard]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases e : i = 56
  · subst i
    rw [if_neg (by omega)]
    exact ⟨s, rfl, rfl, rfl, ha⟩
  by_cases hj : J.get s < 256
  · rw [if_pos ⟨hj, by omega⟩, innerBody s hj, SubProbability.pure_bind, hb, hk]
    obtain ⟨hg, hb', hc, hk', ha'⟩ := pairAcc s (candidates b (3*i)) _ ha
    rw [hb] at hb'
    rw [hk, show 3*i+3 = 3*(i+1) by omega] at hk'
    obtain ⟨t, eq, gt, ct, at'⟩ := innerLoop b xs _ (i+1) (by omega) hb' hk'
      (by rw [takenSucc, ← List.append_assoc, ← List.append_assoc]; exact ha')
    exact ⟨t, eq, gt.trans hg, ct.trans hc, at'⟩
  · rw [if_neg (by tauto)]
    refine ⟨s, rfl, rfl, rfl, ?_⟩
    suffices ∀ n : Nat, i ≤ n → Acc s (xs ++ taken b n) from this 56 hi
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact ha
    | succ n _ ih =>
      rw [takenSucc, ← List.append_assoc, ← List.append_assoc]
      exact fullAcc _ _ _ (fullAcc _ _ _ ih hj) hj
termination_by 56-i

end
end Zswap.Equivalence.Gaudi
