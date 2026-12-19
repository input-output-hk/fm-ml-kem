import GaudisCrypt.Logic.ECConseq
import GaudisCrypt.Logic.AbstractCallUpto

/-! Procedure form of EC's consequence rule with a Hoare triple on
either side. Follows Gaudi's prhlStmt_and_hoare_right for statements. -/

namespace GaudisCrypt

theorem prhlProc_and_hoare_left {s t : ProcedureSignature}
    {p : Procedure s} {q : Procedure t}
    {A : s.ParamType → VariableAssignment → t.ParamType → VariableAssignment → Prop}
    {B : s.ret → VariableAssignment → t.ret → VariableAssignment → Prop}
    {P : s.ParamType → VariableAssignment → Prop} {Q : s.ret → VariableAssignment → Prop}
    (h : prhlProc A p q B) (hl : hoareProc P p Q) :
    prhlProc (fun a g b f => A a g b f ∧ P a g) p q
      (fun r g v f => B r g v f ∧ Q r g) := by
  intro a b g f ⟨hA,hP⟩
  obtain ⟨μ, m₁, m₂, sat⟩ := h a b g f hA
  have hQ : μ.satisfies fun w => Q w.1.1 w.1.2 :=
    GaudisCrypt.Lib.RO.Instantiate.coupling_satisfies_fst (B := fun r : s.ret × VariableAssignment => Q r.1 r.2)
      (by rw [m₁]; exact hl.satisfies hP)
  exact ⟨μ, m₁, m₂, fun w hw => ⟨sat w hw, hQ w hw⟩⟩

theorem prhlProc_and_hoare_right {s t : ProcedureSignature}
    {p : Procedure s} {q : Procedure t}
    {A : s.ParamType → VariableAssignment → t.ParamType → VariableAssignment → Prop}
    {B : s.ret → VariableAssignment → t.ret → VariableAssignment → Prop}
    {P : t.ParamType → VariableAssignment → Prop} {Q : t.ret → VariableAssignment → Prop}
    (h : prhlProc A p q B) (hl : hoareProc P q Q) :
    prhlProc (fun a g b f => A a g b f ∧ P b f) p q
      (fun r g v f => B r g v f ∧ Q v f) := by
  intro a b g f ⟨hA,hP⟩
  obtain ⟨μ, m₁, m₂, sat⟩ := h a b g f hA
  have hQ : μ.satisfies fun w => Q w.2.1 w.2.2 :=
    GaudisCrypt.Lib.RO.Instantiate.coupling_satisfies_snd (B := fun r : t.ret × VariableAssignment => Q r.1 r.2)
      (by rw [m₂]; exact hl.satisfies hP)
  exact ⟨μ, m₁, m₂, fun w hw => ⟨sat w hw, hQ w hw⟩⟩

/-- EC's procedure consequence with a Hoare fact on the left or on both sides.
The explicit target strips Lean annotations before the pinned Gaudi tactic
inspects the judgment. Gaudi then checks both implications. -/
macro "equiv_conseq " h:term:max ppSpace colGt l:term:max ppSpace colGt r:term:max : tactic =>
  `(tactic| (
    change prhlProc _ _ _ _
    equiv_conseq (prhlProc_and_hoare_right (prhlProc_and_hoare_left $h $l) $r)))

macro "equiv_conseq " h:term:max ppSpace colGt l:term:max : tactic =>
  `(tactic| (
    change prhlProc _ _ _ _
    equiv_conseq (prhlProc_and_hoare_left $h $l)))

end GaudisCrypt
