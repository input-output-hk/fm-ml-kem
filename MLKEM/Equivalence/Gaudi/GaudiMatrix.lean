import MLKEM.Equivalence.Gaudi.GaudiVector

/-! The two matrix loops preserve globals and procedure arguments.
The inner loop changes just the selected row. The transpose flag chooses
the order of the two public indices passed to the sampler. -/

namespace MLKEM.Equivalence.Gaudi
open Models.Gaudi GaudisCrypt
noncomputable section

variable [Params] [Keccak]

def rows : Stmt := right (right KPKE.matrix.procedure.body)
def columns : Stmt := left (right (body rows))

abbrev M := localVarLens "a" PolyMat
abbrev Rho := localVarLens "rho" Seed
abbrev Tr := localVarLens "transpose" Bool
abbrev I := localVarLens "i" Nat
abbrev Entry := localVarLens "c" Poly

def cell (rho : Seed) (tr : Bool) (i j : Nat) :=
  if tr then Models.Functional.sampleNTT rho i j else Models.Functional.sampleNTT rho j i

def afterCell (s : S) (x : Poly) :=
  J.set (J.get s+1) (M.set (setEntry (M.get s) (I.get s) (J.get s) x) (Entry.set x s))

def writeResult {α : Type} (x : Setter α S) (s : S) (o : Option α) : Run :=
  match o with
  | none => ⊥
  | some a => pure ((), x.set a s)

omit [Params] [Keccak] in
theorem callResult {sig : ProcedureSignature} {p : Procedure sig}
    (f : sig.ParamType → Option sig.ret) (h : ∀ a, procedureDenotation p a = gaudiResult (f a))
    (x : Setter sig.ret S) (e : Getter sig.ParamType S) (s : S) :
    programDenotation (StmtWithHoles.call x p e) s = writeResult x s (f (e.get s)) := by
  rw [callRun, h]
  cases f (e.get s) with
  | none => exact SubProbability.bot_hbind _
  | some a => exact SubProbability.pure_hbind _ _

theorem columnBody (s : S) :
    Runs (programDenotation (body columns) s)
      (cell (Rho.get s) (Tr.get s) (I.get s) (J.get s)) (fun x t => t = afterCell s x) := by
  have sampleCall := @callResult _ SampleNTT.sample.procedure
    (fun a : Seed × Nat × Nat => Models.Functional.sampleNTT a.1 a.2.1 a.2.2)
    (fun _ => sample _ _ _)
  have start : programDenotation (left (body columns)) s =
      writeResult (liftLens Entry) s (cell (Rho.get s) (Tr.get s) (I.get s) (J.get s)) := by
    simp only [columns, rows, KPKE.matrix.procedure, left, right, body,
      SampleNTT.sample, Module.procedure_proc', iteRun, cell, evalLens, Tr]
    split
    · exact sampleCall (liftLens Entry) ⟨fun u => (Rho.get u, I.get u, J.get u)⟩ s
    · exact sampleCall (liftLens Entry) ⟨fun u => (Rho.get u, J.get u, I.get u)⟩ s
  change Runs (programDenotation (.seq (left (body columns)) (right (body columns))) s) _ _
  rw [seq, start]
  cases cell (Rho.get s) (Tr.get s) (I.get s) (J.get s) with
  | none => exact SubProbability.bot_bind _
  | some x =>
    simp only [columns, rows, KPKE.matrix.procedure, right, left, body, seq, assign, writeResult,
      Runs, SubProbability.pure_bind, liftSet, evalLens, Lens.get_of_disjoint_set, Lens.set_get]
    exact ⟨_, rfl, rfl⟩

def row (rho : Seed) (tr : Bool) (i : Nat) : Option PolyVec :=
  Vector.ofFnM fun j => cell rho tr i j.val

def RowInv (g : Mem) (rho : Seed) (tr : Bool) (i : Nat) (s : S) : Prop :=
  s.globals = g ∧ Rho.get s = rho ∧ Tr.get s = tr ∧ I.get s = i

def ColInv (g : Mem) (rho : Seed) (tr : Bool) (i : Nat) (m : PolyMat) (j : Nat) (s : S) : Prop :=
  RowInv g rho tr i s ∧ J.get s = j ∧
  ∀ k (hk : k < kvec), k ≠ i → (M.get s)[k] = m[k]

theorem columnLoop (rho : Seed) (tr : Bool) (i : Nat) (hi : i < kvec) (s : S)
    (h : RowInv s.globals rho tr i s) (hj : J.get s = 0) :
    Runs (programDenotation columns s) (row rho tr i)
      (fun w t => ColInv s.globals rho tr i (M.get s) kvec t ∧ (M.get t).getD i zeroVec = w) := by
  apply traverse (n := kvec) (cell rho tr i) (fun u => (M.get u).getD i zeroVec)
    (ColInv s.globals rho tr i (M.get s)) columns _ _ s ⟨h, hj, fun _ _ _ => rfl⟩
  · intro j u hu
    change decide (J.get u < kvec) = _
    rw [hu.2.1]
  · rintro j u lt ⟨⟨hg, hr, ht, hu⟩, hj', hm⟩
    have H := columnBody u
    rw [hr, ht, hu, hj'] at H
    cases e : cell rho tr i j with
    | none => rw [e] at H; exact H
    | some x =>
      rw [e] at H
      obtain ⟨_, eq, rfl⟩ := H
      refine ⟨_, eq, ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
      all_goals simp only [afterCell, Lens.get_of_disjoint_set, globals, Lens.set_get,
        hg, hr, ht, hu, hj', setEntry]
      · intro k hk ne
        rw [Vector.getElem_setIfInBounds, if_neg (Ne.symm ne), hm k hk ne]
      · generalize ((M.get u).getD i zeroVec).setIfInBounds j x = y
        unfold Vector.getD Array.getD
        rw [dif_pos (by simpa using hi)]
        change ((M.get u).setIfInBounds i y)[i] = y
        rw [Vector.getElem_setIfInBounds, if_pos rfl]

theorem rowBody (g : Mem) (rho : Seed) (tr : Bool) (i : Nat) (s : S) (hi : i < kvec)
    (h : RowInv g rho tr i s) :
    Runs (programDenotation (body rows) s) (row rho tr i)
      (fun x t => RowInv g rho tr (i+1) t ∧ M.get t = (M.get s).setIfInBounds i x) := by
  obtain ⟨hg, hr, ht, hu⟩ := h
  subst g
  let u := J.set 0 s
  have inv : RowInv u.globals rho tr i u := by
    simp only [RowInv, u, Lens.get_of_disjoint_set, hr, ht, hu, and_self]
  have H := columnLoop rho tr i hi u inv (J.set_get _ _)
  have run : programDenotation (body rows) s =
      (programDenotation columns u >>= fun x =>
        pure ((), I.set (I.get x.2+1) x.2)) := by
    change programDenotation (StmtWithHoles.seq (left (body rows))
      (.seq columns (right (right (body rows))))) s = _
    rw [seq]
    have start : programDenotation (left (body rows)) s = pure ((), u) := by
      simp only [rows, KPKE.matrix.procedure, body, right, left, assign]
      rfl
    rw [start, SubProbability.pure_bind, seq]
    simp only [rows, KPKE.matrix.procedure, body, right, assign, evalLens, liftSet]
  rw [run]
  cases e : row rho tr i with
  | none =>
    rw [e] at H
    rw [show programDenotation columns u = ⊥ from H, SubProbability.bot_bind]
    rfl
  | some x =>
    rw [e] at H
    obtain ⟨t, eq, ⟨⟨gt, rt, tt, it⟩, _, same⟩, val⟩ := H
    rw [eq, SubProbability.pure_bind]
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [RowInv, Lens.get_of_disjoint_set, globals, Lens.set_get, gt, rt, tt, it, u, and_self]
    · simp only [Lens.get_of_disjoint_set]
      apply Vector.ext
      intro k hk
      rw [Vector.getElem_setIfInBounds]
      split
      · subst k
        unfold Vector.getD Array.getD at val
        rw [dif_pos (by simpa using hi)] at val
        exact val
      · rw [same k hk (by omega)]
        simp only [u, Lens.get_of_disjoint_set]

theorem matrix (rho : Seed) (tr : Bool) :
    procedureDenotation KPKE.matrix.procedure (rho, tr) = gaudiResult (Models.Functional.matrix rho tr) := by
  funext g
  let s := I.set 0 (M.set zeroMat ⟨g, KPKE.matrix.procedure.initLocals (rho, tr)⟩)
  have init : RowInv g rho tr 0 s := by
    simp (disch := (dsimp; decide)) only [RowInv, s, globals, Lens.get_of_disjoint_set,
      Lens.set_get, ProcedureWithHoles.initLocals, KPKE.matrix.procedure,
      VariableAssignment.setParams, readInit, readOther, and_self]
  have H : Runs (programDenotation rows s) (Models.Functional.matrix rho tr)
      (fun x t => RowInv g rho tr kvec t ∧ M.get t = x) := by
    apply traverse (n := kvec) (row rho tr) M.get (RowInv g rho tr) rows _ (rowBody g rho tr) s init
    intro i u h
    change decide (I.get u < kvec) = _
    rw [h.2.2.2]
  have start : programDenotation KPKE.matrix.procedure.body
      ⟨g, KPKE.matrix.procedure.initLocals (rho, tr)⟩ = programDenotation rows s := by
    simp only [KPKE.matrix.procedure, seq, assign, SubProbability.pure_bind]
    rfl
  unfold procedureDenotation
  rw [start]
  cases e : Models.Functional.matrix rho tr with
  | none =>
    rw [e] at H
    rw [show programDenotation rows s = ⊥ from H, SubProbability.bot_hbind]
    rfl
  | some x =>
    rw [e] at H
    obtain ⟨t, eq, hg, hm⟩ := H
    rw [eq, SubProbability.pure_hbind]
    change (pure (M.get t, t.globals) : SubProbability (PolyMat × Mem)) = pure (x, g)
    rw [hm, hg.1]

end
end MLKEM.Equivalence.Gaudi
