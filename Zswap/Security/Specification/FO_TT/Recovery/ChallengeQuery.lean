import Zswap.Security.Specification.Gaudi.FramedCall
import GaudisCrypt.Lib.EC.ListFind
import Zswap.Security.Specification.FO_TT.Recovery.ChallengeGuess

set_option ec.strict true
namespace Zswap.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))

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
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc} with glob RA

variable [Countable ciphertext]

theorem count0 (hn : qH + qP = 0)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ]) :
    hoare[ A(AdvH,AdvV).find :
      §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ∧ §RO.RO.m = FMap.empty ==>
      §RO.RO.m = FMap.empty ] := by
  -- EC: conseq ... (A_count (<:RO.RO) (<:O_AdvOW)) ...
  hoare_proc_to_stmt
  hoare_call (G3_count A_count)
  ec_auto; ec_prep
  intro r g h
  have he : (FMap.fdom (RO.RO.m.get g)).card = 0 := by have := h.2.2.2; omega
  apply (FMap.fmap_eqP _ _).mp
  intro x
  have hh : x ∉ FMap.fdom (RO.RO.m.get g) := by simp [Finset.card_eq_zero.mp he]
  simpa [FMap.mem_fdom,FMap.domE] using hh

theorem G3_query_zero (mem : VariableAssignment) (hn : qH + qP = 0)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ]) :
    Pr[ G3(A).main () @ &mem :
      dec (§PKEROM.OW_PCVA.sk).2 §PKEROM.OW_PCVA.cc = some §Gm.m ∧
      FMap.dom §RO.RO.m §Gm.m ] = 0 := by
  -- EC: byphoare => //; hoare. ... by call count0.
  apply Pr_zero_of_hoare
  hoare_proc; stmt_wp; hoare_call (count0 hn A_count)
  stmt_inline*; ec_auto; ec_prep; grind [FMap.mem_empty]

-- Couple the guessed index after inlining the base recovery game.
set_option maxHeartbeats 600000 in
theorem G3_query_guess (mem : VariableAssignment) (hn : 0 < qH + qP)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ]) :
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
  equiv_call_framed (G3_Adv_queryA A_count)
  stmt_inline*; ec_auto; ec_prep
  rintro r₁ g₁ r₂ g₂ ⟨sk,m,_⟩ ⟨_,_,sk',_⟩
    ⟨_,_,⟨_,_,ro,_⟩,cc,_,_,_,hc⟩ i _ ⟨⟨hd,hin⟩,rfl⟩
  have hh := query_index _ _ hc hin
  rw [← ro, hh]
  simpa [cc, sk, sk'] using hd

/-- FO_TT.ec 1902–1952. The count argument alone suffices.
At zero queries the oracle map stays empty, so no index is sampled. -/
theorem G3_OW_CPA_query (mem : VariableAssignment)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ]) :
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
end Zswap.Security.Specification.FO_TT
