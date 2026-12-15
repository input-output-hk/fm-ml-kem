import Zswap.Equivalence.Gaudi.GaudiToPure

/-! Execution rules for deterministic Gaudi statements. An invariant that
keeps the guard true and the body deterministic forces every finite
approximation of the loop to have zero mass. -/

namespace Zswap.Equivalence.Gaudi
open Models.Gaudi GaudisCrypt
noncomputable section
abbrev S := ProgramState
abbrev Mem := VariableAssignment
abbrev Run := SubProbability (Unit × S)

theorem seq (p q : Stmt) (s : S) :
    programDenotation (.seq p q) s =
      (programDenotation p s >>= fun x => programDenotation q x.2) := by
  rw [programDenotation]
  rfl

theorem assign {A : Type} (x : Setter A S) (e : Getter A S) (s : S) :
    programDenotation (.assign x e) s = pure ((), x.set (e.get s) s) := by
  unfold StmtWithHoles.assign
  rw [programDenotation]
  simp only [ProgramDenotation.bind_apply, ProgramDenotation.get, SubProbability.pure_bind,
    ProgramDenotation.toProgramDenotation_apply]
  exact SubProbability.pure_hbind _ _ ▸ SubProbability.pure_bind _ _

theorem callRun {sig : ProcedureSignature} (x : Setter sig.ret S) (p : Procedure sig)
    (e : Getter sig.ParamType S) (s : S) :
    programDenotation (StmtWithHoles.call x p e) s =
      (procedureDenotation p (e.get s) s.globals).hbind fun y =>
        (pure ((), x.set y.1 ⟨y.2, s.locals⟩) : Run) := by
  unfold StmtWithHoles.call
  rw [programDenotation_call']
  simp only [ProgramDenotation.bind_apply, ProgramDenotation.get, SubProbability.pure_bind,
    ProgramDenotation.zoom]
  rw [← SubProbability.hbind_eq_bind, SubProbability.hbind_assoc]
  simp only [SubProbability.pure_hbind]
  rfl

theorem iteRun (c : Getter Bool S) (p q : Stmt) (s : S) :
    programDenotation (.ifThenElse c p q) s =
      if c.get s then programDenotation p s else programDenotation q s := by
  rw [programDenotation]
  simp only [ProgramDenotation.bind_apply, ProgramDenotation.get, SubProbability.pure_bind]
  change (if c.get s then programDenotation p else programDenotation q) s = _
  split <;> rfl

theorem evalLens {A : Type} (x : Lens A S) [c : CurrentState] :
    eval x = x.get c.state := rfl
theorem liftSet {A : Type} (x : Lens A S) (a : A) (s : S) :
    (liftLens x).set a s = x.set a s := rfl
theorem setPair {A B : Type} (x : Lens A S) (y : Lens B S) [x.Disjoint y]
    (v : A × B) (s : S) : (x.pair y).set v s = x.set v.1 (y.set v.2 s) := by cases v; rfl

theorem globals {A : Type} (x : Lens A Mem) (a : A) (s : S) :
    (x.intoLocal.set a s).globals = s.globals := rfl

theorem readInit {A : Type} [Nonempty A] {key : Nat} (n : String)
    (h : key = VariableName.encode n) (g l : Mem) :
    (localVarLens n A h).get ⟨g, l⟩ = (varLens (VariableName.mk n A)).get l := by
  subst key
  rfl

theorem readOther (x y : VariableName) (h : x.name ≠ y.name) (a : y.type) (m : Mem) :
    (varLens x).get ((varLens y).set a m) = (varLens x).get m := by
  classical
  exact Function.update_of_ne (fun e => h (congrArg VariableName.name e)) a m

theorem skipRun (s : S) : programDenotation .skip s = pure ((), s) := by
  rw [programDenotation]
  rfl

theorem unroll (c : Getter Bool S) (p : Stmt) (s : S) :
    programDenotation (.while c p) s =
      if c.get s then programDenotation p s >>= fun x => programDenotation (.while c p) x.2
      else pure ((), s) := by
  rw [programDenotation]
  conv => lhs; rw [while_unroll]
  simp only [ProgramDenotation.bind_apply, ProgramDenotation.get, SubProbability.pure_bind]
  erw [ite_apply]
  rfl

def right : Stmt → Stmt
  | .seq _ q => q
  | _ => .skip

def left : Stmt → Stmt
  | .seq p _ => p
  | _ => .skip

def body : Stmt → Stmt
  | .while _ p => p
  | _ => .skip

def guardOf : Stmt → Getter Bool S
  | .while c _ => c
  | _ => ⟨fun _ => false⟩

abbrev loopAt (p : Stmt) : ProgramDenotation S Unit :=
  programDenotation (.while (guardOf p) (body p))

open OmegaCompletePartialOrder in
theorem forever (c : Getter Bool S) (p : Stmt) (I : S → Prop)
    (step : ∀ s, I s → c.get s = true ∧ ∃ t, programDenotation p s = pure ((), t) ∧ I t)
    (s : S) (h : I s) : programDenotation (.while c p) s = ⊥ := by
  let f := while_iteration (ProgramDenotation.get c) (programDenotation p)
  have iter (n : Nat) (t : S) (ht : I t) : (⇑f)^[n] ⊥ () t = ⊥ := by
    induction n generalizing t with
    | zero => rfl
    | succ n ih =>
      obtain ⟨hc, u, hu, hi⟩ := step t ht
      rw [Function.iterate_succ_apply']
      change ((do
        if ← ProgramDenotation.get c then
          programDenotation p
          (⇑f)^[n] ⊥ ()
        else pure ()) : ProgramDenotation S Unit) t = _
      have get : ProgramDenotation.get c t = pure (true, t) := by
        change (pure (c.get t, t) : SubProbability _) = _
        rw [hc]
      simp only [ProgramDenotation.bind_apply, get, SubProbability.pure_bind, if_true,
        hu, ih u hi]
  rw [programDenotation]
  let ch : Chain Run :=
    ⟨fun n => (⇑f)^[n] ⊥ () s, by
      intro i j _
      simp [iter _ s h]⟩
  change ωSup ch = ⊥
  apply bot_unique
  apply ωSup_le
  intro n
  exact le_of_eq (iter n s h)

end
end Zswap.Equivalence.Gaudi
