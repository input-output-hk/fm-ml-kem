import MLKEM.Equivalence.Gaudi.GaudiSample

/-! A counted loop writing one vector entry per iteration implements
Vector.ofFnM, including when a call diverges before the last index. -/

namespace MLKEM.Equivalence.Gaudi
open Models.Gaudi GaudisCrypt
noncomputable section

theorem ofFnSome {α : Type} {n : Nat} (f : Nat → Option α) (v : Vector α n) :
    (Vector.ofFnM fun i : Fin n => f i.val) = some v ↔ ∀ i (hi : i < n), f i = some v[i] := by
  induction n with
  | zero =>
    rw [Vector.ofFnM_zero]
    have h : v = #v[] := Vector.ext (by intro i hi; omega)
    simp [h]
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    change ((Vector.ofFnM fun i : Fin n => f i.val).bind fun w =>
      (f n).bind fun x => some (w.push x)) = some v ↔ _
    simp only [Option.bind_eq_some_iff, Option.some.injEq]
    constructor
    · rintro ⟨w, hw, x, hx, rfl⟩ i hi
      by_cases h : i = n
      · subst i; rw [Vector.getElem_push_eq]; exact hx
      · rw [Vector.getElem_push_lt (by omega)]
        exact (ih w).mp hw i (by omega)
    · intro h
      let w : Vector α n := Vector.ofFn fun i => v[i.val]'(by omega)
      refine ⟨w, (ih w).mpr ?_, v[n], h n (by omega), ?_⟩
      · intro i hi
        rw [show w[i] = v[i] from Vector.getElem_ofFn hi]
        exact h i (by omega)
      · apply Vector.ext
        intro i hi
        by_cases e : i = n
        · subst i; rw [Vector.getElem_push_eq]
        · rw [Vector.getElem_push_lt (by omega)]
          exact Vector.getElem_ofFn (by omega)

def Runs {α : Type} (r : Run) (o : Option α) (P : α → S → Prop) : Prop :=
  match o with
  | none => r = ⊥
  | some x => ∃ t, r = pure ((), t) ∧ P x t

theorem traverse {α : Type} {n : Nat} (f : Nat → Option α) (v : S → Vector α n)
    (I : Nat → S → Prop) (p : Stmt)
    (guard : ∀ i s, I i s → (guardOf p).get s = decide (i < n))
    (step : ∀ i s, i < n → I i s →
      Runs (programDenotation (body p) s) (f i)
        (fun x t => I (i+1) t ∧ v t = (v s).setIfInBounds i x))
    (s : S) (h : I 0 s) :
    Runs (loopAt p s) (Vector.ofFnM fun i : Fin n => f i.val) (fun w t => I n t ∧ v t = w) := by
  let full := Vector.ofFnM fun i : Fin n => f i.val
  suffices ∀ d i, d+i = n → ∀ u, I i u → (∀ j, j < i → ∀ hj : j < n, f j = some (v u)[j]) →
      Runs (loopAt p u) full (fun w t => I n t ∧ v t = w) from
    this n 0 (by omega) s h (by intro j hj; omega)
  intro d
  induction d with
  | zero =>
    intro i hi u hu hv
    have e : i = n := by omega
    subst i
    have eq : full = some (v u) := (ofFnSome f _).mpr (fun j hj => hv j hj hj)
    unfold loopAt
    rw [eq, unroll, guard _ _ hu, if_neg (by simp)]
    exact ⟨u, rfl, hu, rfl⟩
  | succ d ih =>
    intro i hi u hu hv
    have lt : i < n := by omega
    unfold loopAt
    rw [unroll, guard _ _ hu, if_pos (decide_eq_true lt)]
    have H := step i u lt hu
    cases e : f i with
    | none =>
      have bad : full = none := by
        cases hh : full with
        | none => rfl
        | some a =>
          have := (ofFnSome f a).mp hh i lt
          simp [e] at this
      rw [e] at H
      rw [bad, show programDenotation (body p) u = ⊥ from H, SubProbability.bot_bind]
      rfl
    | some x =>
      rw [e] at H
      obtain ⟨t, run, ht, vt⟩ := H
      rw [run, SubProbability.pure_bind]
      apply ih (i+1) (by omega) t ht
      intro j hj hj'
      rw [vt, Vector.getElem_setIfInBounds]
      split
      · subst j; exact e
      · exact hv _ (by omega) _

end
end MLKEM.Equivalence.Gaudi
