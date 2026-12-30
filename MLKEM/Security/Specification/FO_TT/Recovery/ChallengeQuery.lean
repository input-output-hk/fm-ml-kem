import GaudisCrypt.Logic.ECCallEquiv
import GaudisCrypt.Lib.EC.ListFind
import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeGuess

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

noncomputable abbrev listVars : Finset VariableName :=
  queryVars ∪ (by
    ec_region Orclb1.bad, H_bad_.c, Base.OWL_CPA.pk, Base.OWL_CPA.sk, Base.OWL_CPA.m, Base.OWL_CPA.cc,
      Base.OWL_CPA.l, Base.OWvsIND.Bowl.m0, Base.OWvsIND.Bowl.m1, Base.OWvsIND.Bowl.pk,
      Base.OWvsIND.Bowl.l, Base.BOWp.m'')

omit [DecidableEq plaintext] [Inhabited pkey] [Inhabited skey] [Inhabited ciphertext] [Fintype plaintext] [Inhabited randomness] in
theorem query_index (ro : FMap plaintext randomness) (m : plaintext)
    (hc : ((FMap.fdom ro).card : ℤ) ≤ qH + qP) (hin : FMap.dom ro m) :
    let l := FSet.elems (FMap.fdom ro)
    let i := GaudisCrypt.EC.find (pred1 m) l
    nth default l (if 0 ≤ i ∧ i < qH + qP then i else 0) = m := by
  -- EC: rewrite find_ge0. have := has_find (pred1 m) (elems (fdom ro)).
  intro l i
  have hm : m ∈ l := by simpa [l,FSet.elems,FMap.mem_fdom] using hin
  have he : ∃ x ∈ l, decide (pred1 m x) = true := ⟨m,hm,by simp [pred1]⟩
  have hi : 0 ≤ i ∧ i < qH + qP := by
    have h := List.findIdx_lt_length_of_exists he
    have hl : l.length = (FMap.fdom ro).card := by simp [l,FSet.elems]
    unfold i GaudisCrypt.EC.find
    omega
  rw [if_pos hi]
  -- EC: have := nth_find witness (pred1 m) (elems (fdom ro)).
  have h := nth_find default _ l he
  rw [decide_eq_true_eq] at h
  exact h

/-- EC's byphoare with a zero upper bound. -/
theorem Pr_zero_of_hoare {sig : ProcedureSignature} {p : Procedure sig}
    {E : sig.ret → VariableAssignment → Prop} {a : sig.ParamType} {m : VariableAssignment}
    (h : hoareProc (fun _ _ => True) p (fun r g => ¬ E r g)) :
    (p.Pr a m E : ℝ) = 0 := by
  have hp := hoareProc_iff_phoareProc.mp h
  simp only [not_not] at hp
  have H := Procedure.Pr_of_phoareProc (args := a) (σ := m) hp trivial
  simpa using congrArg ENNReal.toReal H

section
variable (A : PKEROM.PCVA_ADV) [Module.Declared A queryVars]
variable (Z : Module.Varset) [Module.Declared Z queryVars]

variable [Countable ciphertext]

theorem count0 (hn : qH + qP = 0)
    (A_count : PCVACount(A, Z)) :
    hoare[ A(AdvH,AdvV).find :
      §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ∧ §RO.RO.m = FMap.empty ==>
      §RO.RO.m = FMap.empty ] := by
  -- EC: conseq ... (A_count (<:RO.RO) (<:O_AdvOW)) ...
  hoare_proc_to_stmt
  hoare_call (G3_count A_count)
  hoare_auto; ec_prep
  intro r g h
  have he : (FMap.fdom (RO.RO.m.get g)).card = 0 := by have := h.2.2.2; omega
  apply (FMap.fmap_eqP _ _).mp
  intro x
  have hh : x ∉ FMap.fdom (RO.RO.m.get g) := by simp [Finset.card_eq_zero.mp he]
  simpa [FMap.mem_fdom,FMap.domE] using hh

theorem G3_query_zero (mem : VariableAssignment) (hn : qH + qP = 0)
    (A_count : PCVACount(A, Z)) :
    Pr[ G3(A).main () @ &mem :
      dec (§PKEROM.OW_PCVA.sk).2 §PKEROM.OW_PCVA.cc = some §Gm.m ∧
      FMap.dom §RO.RO.m §Gm.m ] = 0 := by
  -- EC: byphoare => //; hoare. ... by call count0.
  apply Pr_zero_of_hoare
  hoare_proc; stmt_wp; hoare_call (count0 hn A_count)
  stmt_inline*; hoare_auto; ec_prep; grind [FMap.mem_empty]

-- Couple the guessed index after inlining the base recovery game.
set_option maxHeartbeats 600000 in
theorem G3_query_guess (mem : VariableAssignment) (hn : 0 < qH + qP)
    (A_count : PCVACount(A, Z)) :
    Pr[ PAP1.Guess((Logged3 A)).main (()) @ &mem :
      phi3 §allGlobals (§res).2 ∧ (§res).1 = psi3 §allGlobals (§res).2 ] ≤
    Pr[ Base.OW_CPA(BasePKE,AdvOW_query(A)).main () @ &mem : §res ] := by
  -- EC: byequiv => //; rewrite /phi /psi /=. proc.
  byequiv
  equiv_proc
  stmt_inline{1} 0; stmt_inline{1} 0
  -- EC: inline{2} 5; inline{2} 8; inline{2} 4; wp; rnd.
  stmt_inline{2} 3; stmt_inline{2} 3; stmt_inline{2} 2
  stmt_wp
  have he : PAP1.indices = range 0 (qH + qP - 1 + 1) := by
    change range 0 (max 1 (qH + qP)) = _
    rw [max_eq_right (by omega), sub_add_cancel]
  simp only [he, dinter]
  equiv_rnd
  -- EC: inline{2} 6; inline{1} 1; wp. call G3_Adv_queryA; inline *; auto => />.
  stmt_inline{2} 2
  stmt_wp
  unfold phi3 psi3
  equiv_call (_ : _ ==> _)
  case callee => exact G3_Adv_queryA A_count
  stmt_inline*; equiv_auto; ec_prep
  rintro r₁ g₁ r₂ g₂ ⟨sk,m,_⟩ ⟨_,_,sk',_⟩
    ⟨_,_,⟨_,_,ro,_⟩,cc,_,_,_,hc⟩ i _ ⟨⟨hd,hin⟩,rfl⟩
  have hh := query_index _ _ hc hin
  rw [← ro, hh]
  simpa [cc, sk, sk'] using hd

/-- FO_TT.ec 1902–1952. The count argument alone suffices.
At zero queries the oracle map stays empty, so no index is sampled. -/
theorem G3_OW_CPA_query (mem : VariableAssignment)
    (A_count : PCVACount(A, Z)) :
    Pr[ G3(A).main () @ &mem :
      dec (§PKEROM.OW_PCVA.sk).2 §PKEROM.OW_PCVA.cc = some §Gm.m ∧
      FMap.dom §RO.RO.m §Gm.m ] ≤
    ((qH + qP : ℤ) : ℝ) * Pr[ Base.OW_CPA(BasePKE,AdvOW_query(A)).main () @ &mem : §res ] := by
  -- EC: case (qH = 0 /\ qP = 0).
  rcases (add_nonneg ge0_qH ge0_qP).eq_or_lt with hz | hn
  · rw [G3_query_zero mem hz.symm A_count, ← hz, Int.cast_zero, zero_mul]
  -- EC: ... PBound G3 phi psi ... byequiv ...
  · rw [G3_guess A mem hn]
    exact mul_le_mul_of_nonneg_left (G3_query_guess mem hn A_count) (by exact_mod_cast hn.le)
end
end MLKEM.Security.Specification.FO_TT
