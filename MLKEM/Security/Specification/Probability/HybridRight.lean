import MLKEM.Security.Specification.Probability.HybridShift
import GaudisCrypt.Logic.ECCallFrame
import GaudisCrypt.Logic.PHoareRnd
import GaudisCrypt.Logic.PHoareConseqProc

set_option ec.strict true
namespace MLKEM.Security.Specification.Hybrid
open GaudisCrypt GaudisCrypt.EC

variable {input output inleaks outleaks outputA : Type}
  [Inhabited input] [Inhabited output] [Inhabited inleaks] [Inhabited outleaks]
  [Inhabited outputA] (cloneName : String) (params : Params)

@[fp_bound] theorem fvP_HybOrcl : FVP.fvP HybOrcl ≤
    (HybOrcl.l.footprint ⊔ HybOrcl.l0.footprint) := by
  fp_module (Lens.pair HybOrcl.l HybOrcl.l0)

@[fp_bound] theorem fvP_OrclCount : FVP.fvP OrclCount ≤ Count.c.footprint := by
  fp_module Count.c

variable [Countable input] [Countable inleaks]

section
declare module Ob <: Orclb {-Count.c, -HybOrcl.l, -HybOrcl.l0}
declare module A <: AdvOrclb {-Count.c, -HybOrcl.l, -HybOrcl.l0, -Ob} with glob RA

/-- Hybrid.ec, lines 301–341. For Hybrid_restr it suffices to retain the
agreement when the right run uses at most q calls. Once its counter exceeds
q it never decreases. There is no need to reason about the left counter
after the bound is exceeded. -/
theorem WRq_GRA_equiv
    (leak_ll : islossless Ob.leaks)
    (left_ll : islossless Ob.orclL)
    (right_ll : islossless Ob.orclR)
    (A_ll : ∀ (Ob0 <: Orclb {-RA}), ∀ (O <: Orcl {-RA}), islossless O.orcl →
      islossless Ob0.leaks → islossless Ob0.orclL → islossless Ob0.orclR →
      islossless A(Ob0,O).main) :
    equiv[ HybGameFixed(A,Ob,R(Ob)).work (x) ~ Rn(Ob,A).main () :
      ={glob A, glob Ob} ∧ §x{1} = q - 1 ==>
        (§Count.c{2} ≤ q → ={glob A, glob Ob, res} ∧ §HybOrcl.l{1} = §Count.c{2}) ] := by
  -- EC: proc. call (: q < Count.c, ...).
  equiv_proc
  stmt_inline*{2}
  equiv_call (_ : q < §Count.c,
    ={glob Ob} ∧ §HybOrcl.l0{1} = q - 1 ∧ §HybOrcl.l{1} = §Count.c{2} ∧ 0 ≤ §HybOrcl.l{1},
    True)
  case ll => exact A_ll
  case pre => have := q_ge0; ec_auto; ec_progress
  all_goals try assumption
  case oracle =>
    -- EC: proc; inline {2} Count.incr; wp. if{1}.
    equiv_proc; stmt_inline*; stmt_wp; stmt_if{1}
    · -- EC: by call {1} losslessOb1; call {2} losslessOb2; auto=> /#.
      equiv_call{1} left_ll; equiv_call{2} right_ll / Count.c
      ec_auto; ec_progress
    · stmt_if{1} <;> equiv_call (_ : ={glob A, glob Ob}) <;> ec_auto <;> ec_prep <;> grind
  -- Gaudi requires unconditional losslessness for each oracle.
  case left => islossless <;> assumption
  case right_ll => islossless; assumption
  case right =>
    apply phoareProc_eq_one_of_hoare_lossless (by islossless; assumption)
    hoare_proc; stmt_inline*; stmt_wp; hoare_call (: True ==> True) / Count.c
    all_goals first | exact hoareProc_true _ | (ec_auto; ec_progress)
  -- EC: by conseq Obleaks. by move=> &1; conseq losslessL.
  -- The same rule handles both direct oracle calls.
  case oracle =>
    equiv_proc_to_stmt; equiv_call (_ : ={glob A, glob Ob}); ec_auto; ec_progress
  case right =>
    apply phoareProc_eq_one_of_hoare_lossless leak_ll
    hoare_proc_to_stmt
    hoare_call (: True ==> True) / Count.c
    all_goals first | exact hoareProc_true _ | ec_auto
  case oracle =>
    equiv_proc_to_stmt; equiv_call (_ : ={glob A, glob Ob}); ec_auto; ec_progress
  case right =>
    apply phoareProc_eq_one_of_hoare_lossless left_ll
    hoare_proc_to_stmt
    hoare_call (: True ==> True) / Count.c
    all_goals first | exact hoareProc_true _ | ec_auto
  case oracle =>
    equiv_proc_to_stmt; equiv_call (_ : ={glob A, glob Ob}); ec_auto; ec_progress
  case right =>
    apply phoareProc_eq_one_of_hoare_lossless right_ll
    hoare_proc_to_stmt
    hoare_call (: True ==> True) / Count.c
    all_goals first | exact hoareProc_true _ | ec_auto

/-- Apply the right-game call bound here, moving this consequence step
from Hybrid_restr (lines 594–614) to the endpoint comparison. -/
theorem WRq_GRA (mem : VariableAssignment)
    (p : Quotient (FVP.fvP A ⊔ FVP.fvP Ob)ᶜ.orbit_setoid → ℤ → outputA → Prop)
    (leak_ll : islossless Ob.leaks)
    (left_ll : islossless Ob.orclL)
    (right_ll : islossless Ob.orclR)
    (A_ll : ∀ (Ob0 <: Orclb {-RA}), ∀ (O <: Orcl {-RA}), islossless O.orcl →
      islossless Ob0.leaks → islossless Ob0.orclL → islossless Ob0.orclR →
      islossless A(Ob0,O).main)
    (bound : hoare[ Rn(Ob,A).main : True ==> §Count.c ≤ q ]) :
    Pr[ HybGameFixed(A,Ob,R(Ob)).work (q-1) @ &mem : p (view.get §allGlobals) §HybOrcl.l §res ] =
    Pr[ Rn(Ob,A).main () @ &mem : p (view.get §allGlobals) §Count.c §res ] := by
  byequiv
  refine prhlProc_conseq (prhlProc_and_hoare_right (WRq_GRA_equiv leak_ll left_ll right_ll A_ll)
    bound) ?_ ?_
  · rintro a g b f h; simp_all; rfl
  · rintro a g b f ⟨eq, le⟩
    obtain ⟨⟨he,hres⟩,hc⟩ := eq le
    simp_all [view]

/-- With zero calls allowed, both endpoints coincide by WLR_shift at
index zero. This uses the Rn bound of Hybrid_restr. -/
theorem Hybrid0 (mem : VariableAssignment)
    (p : Quotient (FVP.fvP A ⊔ FVP.fvP Ob)ᶜ.orbit_setoid → ℤ → outputA → Prop)
    (leak_ll : islossless Ob.leaks)
    (left_ll : islossless Ob.orclL)
    (right_ll : islossless Ob.orclR)
    (A_ll : ∀ (Ob0 <: Orclb {-RA}), ∀ (O <: Orcl {-RA}), islossless O.orcl →
      islossless Ob0.leaks → islossless Ob0.orclL → islossless Ob0.orclR →
      islossless A(Ob0,O).main)
    (bound : hoare[ Rn(Ob,A).main : True ==> §Count.c ≤ q ])
    (hz : q = 0) :
    Pr[ Ln(Ob,A).main () @ &mem : p (view.get §allGlobals) §Count.c §res ] =
    Pr[ Rn(Ob,A).main () @ &mem : p (view.get §allGlobals) §Count.c §res ] := by
  -- EC: Hybrid0 (lines 371–410) repeats the zero-query coupling.
  rw [← WL0_GLA mem p, ← WRq_GRA mem p leak_ll left_ll right_ll A_ll bound, hz]
  exact WLR_shift mem 0 p
end
end MLKEM.Security.Specification.Hybrid
