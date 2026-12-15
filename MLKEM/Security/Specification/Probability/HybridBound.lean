import MLKEM.Security.Specification.Probability.HybridRight
import MLKEM.Security.Specification.Probability.Means

/-! EasyCrypt Hybrid.ec, bounded-query identity (lines 412–464,
594–645). The two direct endpoints suffice for the restricted theorem.
The events see the joint global state of A and Ob, total call count,
and final result. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Hybrid
open GaudisCrypt GaudisCrypt.EC

variable {input output inleaks outleaks outputA : Type}
  [Inhabited input] [Inhabited output] [Inhabited inleaks] [Inhabited outleaks]
  [Inhabited outputA] (cloneName : String) (params : Params)

clone MLKEM.Security.Specification.Means as M with
  type input <- ℤ, type output <- outputA,
  op d <- dinter 0 (max 0 (q-1))

section
declare module Ob <: Orclb {-Count.c, -HybOrcl.l, -HybOrcl.l0}
declare module A <: AdvOrclb {-Count.c, -HybOrcl.l, -HybOrcl.l0, -Ob} with glob RA


/-- The selected index is local to Rand. Swap the two counter writes
to obtain exactly the initial state used by HybGame. -/
theorem game_mean (O : Orcl) (mem : VariableAssignment)
    (p : Quotient (FVP.fvP A ⊔ FVP.fvP Ob)ᶜ.orbit_setoid → ℤ → outputA → Prop) (pos : 0 < q) :
    Pr[ HybGame(A,Ob,O).main () @ &mem : p (view.get §allGlobals) §HybOrcl.l §res ] =
    (1 / (q : ℝ)) * ∑ i ∈ Finset.range q.toNat,
      Pr[ HybGameFixed(A,Ob,O).work ((i : ℤ)) @ &mem : p (view.get §allGlobals) §HybOrcl.l §res ] := by
  let ev := fun (_ : ℤ) (g : VariableAssignment) (r : outputA) => p (view.get g) (HybOrcl.l.get g) r
  -- EC: have Hfin: is_finite (support [0..max 0 (q - 1)]).
  let s := (Finset.range q.toNat).image (fun n : ℕ => (n : ℤ))
  have hs : ∀ x ∈ M.d.support, x ∈ s := by
    intro x hx
    have := (supp_dinter _ _ _).mp hx
    exact Finset.mem_image.mpr ⟨x.toNat, Finset.mem_range.mpr (by omega), by omega⟩
  -- EC: have Huni : forall (x : int), x \in [0..max 0 (q - 1)] => ...
  have hr : ∀ x ∈ s, mu1 M.d x = 1 / (q : ℝ) := by
    intro x hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
    have h := Finset.mem_range.mp hn
    change mu1 (dinter 0 (max 0 (q-1))) _ = _
    rw [dinter1E, if_pos (by omega), show max 0 (q-1) - 0 + 1 = q by omega]
  -- EC: have := M.Mean_uni (HybGameFixed(L(Ob))) &m ev (1%r/q%r) _ _ ...
  have H := M.Mean_uni (HybGameFixed(A,Ob,O)) mem ev s hs _ hr
  unfold s at H
  rw [Finset.sum_image (by exact_mod_cast Int.ofNat_injective.injOn)] at H
  refine Eq.trans ?_ H
  -- EC: GLB_WL and GRB_WR. Hybrid_restr already uses the unwrapped game.
  byequiv
  equiv_proc
  have e : M.Worker.work (HybGameFixed(A,Ob,O)) =
      Module.app (Module.app (Module.app HybGameFixed.work A) Ob) O := HybGameFixed.apply_simp A Ob O
  simp only [e,HybGameFixed.work.apply_simp]
  stmt_inline{2} 0
  stmt_swap{2} 4 -1
  stmt_wp
  equiv_call
  ec_auto; ec_prep

variable [Countable input] [Countable inleaks]

/-- EasyCrypt Hybrid_restr. A bound on the counted right game suffices.
Applying it directly in WRq_GRA avoids both extra wrappers for counting
and the intermediate unrestricted theorem. -/
theorem Hybrid_restr (mem : VariableAssignment)
    (p : Quotient (FVP.fvP A ⊔ FVP.fvP Ob)ᶜ.orbit_setoid → ℤ → outputA → Prop)
    (leak_ll : islossless Ob.leaks)
    (left_ll : islossless Ob.orclL)
    (right_ll : islossless Ob.orclR)
    (A_ll : ∀ (Ob0 <: Orclb {-RA}), ∀ (O <: Orcl {-RA}), islossless O.orcl →
      islossless Ob0.leaks → islossless Ob0.orclL → islossless Ob0.orclR →
      islossless A(Ob0,O).main)
    (bound : hoare[ Rn(Ob,A).main : True ==> §Count.c ≤ q ]) :
    Pr[ Ln(Ob,A).main () @ &mem : p (view.get §allGlobals) §Count.c §res ] -
    Pr[ Rn(Ob,A).main () @ &mem : p (view.get §allGlobals) §Count.c §res ] =
    (q : ℝ) * (Pr[ HybGame(A,Ob,L(Ob)).main () @ &mem : p (view.get §allGlobals) §HybOrcl.l §res ] -
      Pr[ HybGame(A,Ob,R(Ob)).main () @ &mem : p (view.get §allGlobals) §HybOrcl.l §res ]) := by
  -- EC: move => p'; case: (q = 0) => [q_0|qN0].
  by_cases hz : q = 0
  · rw [Hybrid0 mem p leak_ll left_ll right_ll A_ll bound hz, sub_self, hz]
    simp
  have pos := lt_of_le_of_ne q_ge0 (Ne.symm hz)
  -- EC: rewrite (GLB_WL &m p') (GRB_WR &m p').
  rw [game_mean _ mem p pos, game_mean _ mem p pos, ← mul_sub, ← mul_assoc,
    mul_one_div, div_self (by exact_mod_cast hz), one_mul, ← Finset.sum_sub_distrib]
  -- EC: simplify p'; rewrite -(WL0_GLA &m p) -(WRq_GRA &m p).
  rw [← WL0_GLA mem p, ← WRq_GRA mem p leak_ll left_ll right_ll A_ll bound]
  let f := fun i : ℕ =>
    Pr[ HybGameFixed(A,Ob,L(Ob)).work ((i : ℤ)) @ &mem : p (view.get §allGlobals) §HybOrcl.l §res ]
  have last : f q.toNat =
      Pr[ HybGameFixed(A,Ob,R(Ob)).work (q-1) @ &mem : p (view.get §allGlobals) §HybOrcl.l §res ] := by
    unfold f
    rw [Int.toNat_of_nonneg pos.le]
    exact WLR_shift mem q p
  rw [← last]
  change f 0 - f q.toNat = _
  -- EC: rewrite (big_reindex _ _ (fun x=> x - 1) (fun x=> x + 1) ...).
  rw [← Finset.sum_range_sub' f]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold f
  -- EC: by rewrite (WLR_shift &m n p' _) 1:/# /p'.
  rw [WLR_shift mem (↑(i+1 : ℕ)) p, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
end
end MLKEM.Security.Specification.Hybrid
