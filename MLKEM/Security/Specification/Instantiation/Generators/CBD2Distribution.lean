import MLKEM.Security.Specification.Instantiation.Generators.CBD2RandomFunction
import GaudisCrypt.Logic.ByPrEquiv

/-! The invariant is the probability of completing the current prefix
to a fixed vector. Gaudi's two pHoare loop rules give exact equality. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Models.Gaudi
open scoped Classical

variable [p : Models.Gaudi.Params]

module Single {
  proc vec (_s : Nat) : PolyVec {
    var v : PolyVec;
    v <$ shortVec;
    return $v
  };
}

def extendVec (v : PolyVec) (i : Nat) {n : Nat} (xs : Fin n → Poly) : PolyVec :=
  Vector.ofFn fun j => if h : i ≤ j.val ∧ j.val - i < n then xs ⟨j.val - i, h.2⟩ else v[j.val]

theorem extend_cons (v : PolyVec) (i : Nat) {n : Nat} (x : Poly) (xs : Fin n → Poly) :
    extendVec v i (Fin.consEquiv (fun _ => Poly) (x,xs)) =
      extendVec (v.setIfInBounds i x) (i+1) xs := by
  apply Vector.ext
  intro j hj
  simp only [extendVec, Vector.getElem_ofFn, Vector.getElem_setIfInBounds]
  by_cases e : i = j
  · subst j
    simp [Fin.consEquiv]
  by_cases h : i ≤ j ∧ j - i < n+1
  · have h' : i+1 ≤ j ∧ j-(i+1) < n := by omega
    rw [dif_pos h, dif_pos h']
    have eq : (⟨j-i,h.2⟩ : Fin (n+1)) = (⟨j-(i+1),h'.2⟩ : Fin n).succ :=
      Fin.ext (by simp; omega)
    rw [eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.cons_succ]
  · have h' : ¬ (i+1 ≤ j ∧ j-(i+1) < n) := by omega
    rw [dif_neg h, dif_neg h']
    split <;> first | rfl | omega

noncomputable def remaining (goal v : PolyVec) (i : Nat) : ENNReal :=
  (MLWE.dvector shortPoly (kvec-i)).expected fun xs => indicatorE (extendVec v i xs = goal)

theorem remaining_step (goal v : PolyVec) (i : Nat) (hi : i < kvec) :
    remaining goal v i =
      shortPoly.expected fun x => remaining goal (v.setIfInBounds i x) (i+1) := by
  unfold remaining
  rw [show kvec - i = kvec - (i+1) + 1 by omega, MLWE.dvector]
  simp only [dprod, SubProbability.expected_bind, expected_pure, extend_cons]

theorem remaining_exit (goal v : PolyVec) (i : Nat) (hi : ¬ i < kvec) :
    remaining goal v i = indicatorE (v = goal) := by
  unfold remaining
  rw [Nat.sub_eq_zero_of_le (by omega), MLWE.dvector, dunit, expected_pure]
  have h : extendVec v i (Fin.elim0 : Fin 0 → Poly) = v := by
    ext j hj
    simp [extendVec]
  rw [h]

theorem remaining_init (goal : PolyVec) :
    remaining goal zeroVec 0 = shortVec.1 {goal} := by
  have h (xs : Fin kvec → Poly) : extendVec zeroVec 0 xs = Vector.ofFn xs := by
    ext j hj
    simp [extendVec]
  rw [mu1_eq_expected, shortVec, iid, SubProbability.expected_bind]
  simp only [remaining, Nat.sub_zero, expected_pure, h, indicatorE]

  apply congrArg (MLWE.dvector shortPoly kvec).expected
  funext xs
  by_cases e : Vector.ofFn xs = goal <;> simp [e]

theorem independent_eq : equiv[ Independent.vec ~ Single.vec : True ==> ={res} ] := by
  bypr (res{1}) (res{2})
  intro a m b n goal _
  have fin : shortVec.1 {goal} ≠ ⊤ := by
    rw [mu1_eq_expected]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (SubProbability.expected_le_one _ (fun _ => by split <;> simp))
  trans (shortVec.1 {goal}).toReal
  · byphoare (: True ==> _)
    simp only [ENNReal.ofReal_toReal fin]
    phoare_proc
    apply phoareStmt_eq_of_le_ge
    · phoare_while_le (remaining goal §v §i)
      case body =>
        phoare_wp 3; phoare_skip
        intro i v h
        rw [remaining_step goal v i (of_decide_eq_true h)]
      case exit =>
        intro i v h
        rw [remaining_exit goal v i (of_decide_eq_false h)]
      ec_auto; exact (remaining_init goal).le
    · phoare_while_ge (remaining goal §v §i) variant (kvec - §i)
      case body =>
        phoare_wp 3; phoare_skip
        intro i v h
        rw [remaining_step goal v i (of_decide_eq_true h)]
      case exit =>
        intro i v h
        rw [remaining_exit goal v i (of_decide_eq_false h)]
      case decreases =>
        intro k; ec_auto; ec_prep; omega
      ec_auto; exact (remaining_init goal).ge
  · symm; byphoare (: True ==> _)
    phoare_proc; ec_auto
    rw [ENNReal.ofReal_toReal fin, mu1_eq_expected]
    apply congrArg shortVec.expected
    funext x
    by_cases h : x = goal <;> simp [indicatorE,h]

variable [Keccak]

theorem sampler_rf (s : Nat) (hs : s ≤ kvec) :
    equiv[ Sampler(Noise.RF).vec ~ Single.vec :
      §arg{1} = s ∧ freshFrom §Noise.RF.m{1} s ==>
      ={res} ∧ freshFrom §Noise.RF.m{1} (s + kvec) ] := by
  refine prhlProc_conseq ((sampler_ideal s hs).trans independent_eq) ?_ ?_
  · intro a m _ _ h
    exact ⟨a, m, ⟨rfl,h⟩, trivial⟩
  · rintro _ _ _ _ ⟨_, _, ⟨e, h⟩, e'⟩
    exact ⟨e.trans e', h⟩

end MLKEM.Security.Specification.Formosa
