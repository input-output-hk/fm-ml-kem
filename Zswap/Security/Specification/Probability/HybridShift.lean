import Zswap.Security.Specification.Probability.Hybrid

set_option ec.strict true
namespace Zswap.Security.Specification.Hybrid
open GaudisCrypt GaudisCrypt.EC

variable {input output inleaks outleaks outputA : Type}
  [Inhabited input] [Inhabited output] [Inhabited inleaks] [Inhabited outleaks]
  [Inhabited outputA] (cloneName : String) (params : Params)
  [Countable input] [Countable inleaks]

section
declare module Ob <: Orclb {-Count.c, -HybOrcl.l, -HybOrcl.l0}
declare module A <: AdvOrclb {-Count.c, -HybOrcl.l, -HybOrcl.l0, -Ob}

/-- Hybrid.ec, lines 342–364. The local shift does not use 1 ≤ v ≤ q−1.
Keeping it general lets us use v = 0 for the zero-query case. -/
theorem WLR_shift_equiv (v : ℤ) :
    equiv[ HybGameFixed(A,Ob,L(Ob)).work (x) ~ HybGameFixed(A,Ob,R(Ob)).work (x) :
      ={glob A, glob Ob} ∧ §x{1} = v ∧ §x{2} = v - 1 ==>
      ={glob A, glob Ob, HybOrcl.l, res} ] := by
  -- EC: proc. call (: ={glob Ob, HybOrcl.l} /\ ...).
  equiv_proc
  equiv_call (_ : ={glob Ob, HybOrcl.l} ∧ §HybOrcl.l0{1} = v ∧ §HybOrcl.l0{2} = v - 1)
  · -- EC: proc. if{1}.
    equiv_proc; stmt_wp; stmt_if{1}
    · -- EC: by rcondt{2} 1; [ | wp; call Oborcl1 ]; auto=> /#.
      stmt_rcondt{2} 1
      · intro σ; ec_auto; ec_progress
      equiv_call (_ : ={glob A, glob Ob})
      ec_auto; ec_progress
    · stmt_if{1}
      · stmt_rcondt{2} 1
        · intro σ; ec_auto; ec_progress
        equiv_call (_ : ={glob A, glob Ob})
        ec_auto; ec_progress
      · -- EC: rcondf{2} 1; first by auto=> /#. by if{2}; wp; call Oborcl2; wp.
        stmt_rcondf{2} 1
        · intro σ; ec_auto; ec_progress
        stmt_if{2} <;> equiv_call (_ : ={glob A, glob Ob}) <;> ec_auto
  -- EC: by conseq Obleaks. by conseq Oborcl1. by conseq Oborcl2.
  · equiv_proc_to_stmt; equiv_call (_ : ={glob A, glob Ob}); ec_auto; ec_progress
  · equiv_proc_to_stmt; equiv_call (_ : ={glob A, glob Ob}); ec_auto; ec_progress
  · equiv_proc_to_stmt; equiv_call (_ : ={glob A, glob Ob}); ec_auto; ec_progress
  ec_auto; ec_progress

noncomputable abbrev view := (FVP.fvP A ⊔ FVP.fvP Ob).touched_getter

theorem WLR_shift (mem : VariableAssignment) (v : ℤ)
    (p : Quotient (FVP.fvP A ⊔ FVP.fvP Ob)ᶜ.orbit_setoid → ℤ → outputA → Prop) :
    Pr[ HybGameFixed(A,Ob,L(Ob)).work (v) @ &mem : p (view.get §allGlobals) §HybOrcl.l §res ] =
    Pr[ HybGameFixed(A,Ob,R(Ob)).work (v-1) @ &mem : p (view.get §allGlobals) §HybOrcl.l §res ] := by
  byequiv
  refine prhlProc_conseq (WLR_shift_equiv v) ?_ ?_
  · rintro a g b f h
    simp_all; exact ⟨rfl,rfl⟩
  · rintro a g b f h
    simp_all [view]

/-- Hybrid.ec, lines 261–300. When the index is zero the fixed game
always calls the left oracle. This invariant holds for any number of
queries, so this endpoint needs no up-to-bad argument. -/
theorem WL0_GLA_equiv :
    equiv[ HybGameFixed(A,Ob,L(Ob)).work (x) ~ Ln(Ob,A).main () :
      ={glob A, glob Ob} ∧ §x{1} = 0 ==>
      ={glob A, glob Ob, res} ∧ §HybOrcl.l{1} = §Count.c{2} ] := by
  -- EC: proc. call (: q < Count.c, ...).
  equiv_proc
  stmt_inline*{2}
  equiv_call (_ : ={glob Ob} ∧ §HybOrcl.l0{1} = 0 ∧ §HybOrcl.l{1} = §Count.c{2} ∧
    0 ≤ §HybOrcl.l{1})
  · equiv_proc; stmt_inline*; stmt_wp; stmt_if{1}
    · equiv_call (_ : ={glob A, glob Ob})
      ec_auto; ec_progress
    · -- EC: rcondt {1} 1; first by auto=> /#.
      stmt_rcondt{1} 1
      · intro σ; ec_auto; ec_progress
      equiv_call (_ : ={glob A, glob Ob})
      ec_auto; ec_progress
  -- EC: by conseq Obleaks. by conseq Oborcl1. by conseq Oborcl2.
  · equiv_proc_to_stmt; equiv_call (_ : ={glob A, glob Ob}); ec_auto; ec_progress
  · equiv_proc_to_stmt; equiv_call (_ : ={glob A, glob Ob}); ec_auto; ec_progress
  · equiv_proc_to_stmt; equiv_call (_ : ={glob A, glob Ob}); ec_auto; ec_progress
  ec_auto; ec_progress

theorem WL0_GLA (mem : VariableAssignment)
    (p : Quotient (FVP.fvP A ⊔ FVP.fvP Ob)ᶜ.orbit_setoid → ℤ → outputA → Prop) :
    Pr[ HybGameFixed(A,Ob,L(Ob)).work (0) @ &mem : p (view.get §allGlobals) §HybOrcl.l §res ] =
    Pr[ Ln(Ob,A).main () @ &mem : p (view.get §allGlobals) §Count.c §res ] := by
  byequiv
  refine prhlProc_conseq WL0_GLA_equiv ?_ ?_
  · rintro a g b f h; simp_all; rfl
  · rintro a g b f h; simp_all [view]

end
end Zswap.Security.Specification.Hybrid
