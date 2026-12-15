import MLKEM.Equivalence.Gaudi.GaudiBlock

/-! The two least fixed points agree. For a returned value, fixed-point
induction follows the successful prefix of the pure stream. For divergence,
each Gaudi iteration preserves the absence of a pure result. -/

namespace MLKEM.Equivalence.Gaudi
open Models.Gaudi GaudisCrypt
noncomputable section

variable [Keccak]

def beginBlock (s : S) (v : State × Bytes 168) :=
  K.set 0 (C.set v.1 (B.set v.2 s))

theorem outerBody (s : S) (xs : List Coeff) (h : Acc s xs) :
    let v := Keccak.shake128Squeeze (C.get s)
    ∃ t, programDenotation (body outer) s = pure ((), t) ∧ t.globals = s.globals ∧
      C.get t = v.1 ∧ Acc t (xs ++ Models.Functional.accepted v.2) := by
  let v := Keccak.shake128Squeeze (C.get s)
  let t := beginBlock s v
  obtain ⟨u, eq, hg, hc, hu⟩ := innerLoop v.2 xs t 0 (by decide)
    (by simp only [t, beginBlock, Lens.get_of_disjoint_set, Lens.set_get])
    (by simp only [t, beginBlock, Lens.set_get])
    (by simpa only [t, beginBlock, Acc, Lens.get_of_disjoint_set, show taken v.2 0 = [] by rfl,
      List.append_nil] using h)
  refine ⟨u, ?_, hg.trans (by rfl), hc.trans ?_, hu⟩
  · simp only [outer, SampleNTT.sample.procedure, right, body, seq, assign, liftSet, setPair,
      evalLens, SubProbability.pure_bind]
    exact eq
  · simp only [t, beginBlock, Lens.get_of_disjoint_set, Lens.set_get]
    rfl

def Returned (p : Poly) (c : State) (xs : List Coeff) (r : Option Poly) : Prop :=
  r = some p → ∀ u : S, C.get u = c → Acc u xs →
    ∃ t, programDenotation outer u = pure ((), t) ∧ t.globals = u.globals ∧ A.get t = p

theorem done (p : Poly) : ∀ c ys, Returned p c ys (Models.Functional.fillPoly c ys) := by
  apply Models.Functional.fillPoly.fixpoint_induct (fun f => ∀ c ys, Returned p c ys (f c ys))
  · refine Lean.Order.admissible_pi_apply (β := fun _ : State => List Coeff → Option Poly)
      (fun c f => ∀ ys, Returned p c ys (f ys)) ?_
    intro c
    refine Lean.Order.admissible_pi_apply (β := fun _ : List Coeff => Option Poly) (Returned p c) ?_
    intro ys
    exact Lean.Order.admissible_flatOrder (b := (none : Option Poly)) (Returned p c ys)
      (by intro eq; contradiction)
  · intro f ih c ys eq u hcu hu
    have hl := hu.1
    have guard : (guardOf outer).get u = decide (J.get u < 256) := rfl
    change ∃ t, loopAt outer u = _ ∧ _
    unfold loopAt
    rw [unroll, guard]
    simp only [decide_eq_true_eq]
    dsimp only at eq
    split at eq
    · rename_i h
      rw [if_neg (by omega)]
      refine ⟨u, rfl, rfl, ?_⟩
      have ha := hu.2
      rw [show J.get u = 256 by omega,
        List.take_of_length_le (by rw [Vector.length_toList])] at ha
      rw [← Option.some.inj eq, ← Vector.toList_inj]
      exact ha
    · rw [if_pos (by omega)]
      obtain ⟨t, ht, hg, hc, ha⟩ := outerBody u ys hu
      rw [hcu] at hc ha
      obtain ⟨v, hv, gv, av⟩ := ih _ _ eq t hc ha
      rw [ht, SubProbability.pure_bind]
      exact ⟨v, hv, gv.trans hg, av⟩

theorem diverges (s : S) (xs : List Coeff) (ha : Acc s xs)
    (hn : Models.Functional.fillPoly (C.get s) xs = none) : programDenotation outer s = ⊥ := by
  change loopAt outer s = _
  apply forever (guardOf outer) (body outer)
    (fun u => ∃ ys, Acc u ys ∧ Models.Functional.fillPoly (C.get u) ys = none) _ s ⟨xs, ha, hn⟩
  rintro u ⟨ys, hu, eq⟩
  rw [Models.Functional.fillPoly.eq_1] at eq
  split at eq
  · contradiction
  · obtain ⟨t, ht, _, hc, ha'⟩ := outerBody u ys hu
    refine ⟨?_, t, ht, _, ha', ?_⟩
    · change decide (J.get u < 256) = true
      have := hu.1
      exact decide_eq_true (by omega)
    · rw [hc]
      exact eq

def sampleStart (g : Mem) (rho : Seed) (x y : Nat) : S :=
  J.set 0 (A.set zeroPoly (C.set (initXof rho x y)
    ⟨g, SampleNTT.sample.procedure.initLocals (rho, x, y)⟩))

theorem sample (rho : Seed) (x y : Nat) :
    procedureDenotation SampleNTT.sample.procedure (rho, x, y) =
      gaudiResult (Models.Functional.sampleNTT rho x y) := by
  funext g
  let s := sampleStart g rho x y
  have hc : C.get s = initXof rho x y := by
    simp only [s, sampleStart, Lens.get_of_disjoint_set, Lens.set_get]
  have ha : Acc s [] := by simp [Acc, s, sampleStart, Lens.get_of_disjoint_set, Lens.set_get]
  have hg : s.globals = g := rfl
  have start : programDenotation SampleNTT.sample.procedure.body
      ⟨g, SampleNTT.sample.procedure.initLocals (rho, x, y)⟩ = programDenotation outer s := by
    simp (disch := (dsimp; decide)) only [SampleNTT.sample.procedure, seq, assign, liftSet,
      ProcedureWithHoles.initLocals, VariableAssignment.setParams, evalLens, readInit, readOther,
      SubProbability.pure_bind, Lens.set_get]
    rfl
  unfold procedureDenotation Models.Functional.sampleNTT
  rw [start]
  cases eq : Models.Functional.fillPoly (initXof rho x y) [] with
  | none =>
    rw [diverges s [] ha (by rw [hc, eq]), SubProbability.bot_hbind]
    rfl
  | some p =>
    obtain ⟨t, ht, gt, at'⟩ := done p _ _ eq s hc ha
    rw [ht, SubProbability.pure_hbind]
    change (pure (A.get t, t.globals) : SubProbability (Poly × Mem)) = pure (p, g)
    rw [gt, hg, at']

end
end MLKEM.Equivalence.Gaudi
