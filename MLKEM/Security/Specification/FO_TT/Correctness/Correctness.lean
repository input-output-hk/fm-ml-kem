import MLKEM.Security.Specification.FO_TT.Correctness.LastQuery

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))

/-- The first failing entry in the complete log is also a failure in the
second execution if its index was guessed correctly (FO_TT.ec, lines 632–743). -/
theorem Aligned.first_failure {α β : Type} [Inhabited α] [DecidableEq α]
    {m m' : FMap α β} {l l' : List α} {i lim : ℤ}
    (h : Aligned m m' l l' i lim) (P : α → Prop) [inst : DecidablePred P]
    (ex : ∃ x ∈ l, P x)
    (hi : i = let j := GaudisCrypt.EC.find (fun a => decide (P a)) l
      if 0 ≤ j ∧ j < lim then j else 0) :
    (0 ≤ i ∧ i < (l'.length : ℤ)) ∧ P (nth default l' i) ∧
    FMap.dom m' (nth default l' i) ∧
    FMap.get m (nth default l' i) = FMap.get m' (nth default l' i) := by
  -- EC: rewrite ifT in H; 1: by smt(find_ge0 has_find).
  let p := fun a => decide (P a)
  have he : ∃ x ∈ l, p x = true := by simpa [p] using ex
  have lt := List.findIdx_lt_length_of_exists he
  have b := h.2.2.2.1.1
  have hidx : i = (l.findIdx p : ℤ) := by
    change i = if 0 ≤ (l.findIdx p : ℤ) ∧ (l.findIdx p : ℤ) < lim then _ else _ at hi
    rw [if_pos (by omega)] at hi
    exact hi
  have lt' : i < (l'.length : ℤ) := lt_of_not_ge (mt h.1.mpr (by omega))
  have ok : 0 ≤ i ∧ i < (l'.length : ℤ) := ⟨by omega, lt'⟩
  have at_i : P l[i.toNat] := by
    have e : i.toNat = l.findIdx p := by omega
    have he' : p l[i.toNat] = true := by
      exact ((List.findIdx_eq (by omega : i.toNat < l.length)).mp e.symm).1
    exact of_decide_eq_true he'
  -- EC: have := nth_take witness (CO1.i{2} + 1) ... ; smt(nth_find nth_take ...).
  have idx : i.toNat < (i+1).toNat := by omega
  have nav : l[i.toNat] = l'[i.toNat] := by
    have ht := h.2.2.1
    have h₁ : i.toNat < (l.take (i+1).toNat).length := by simp; omega
    have h₂ : i.toNat < (l'.take (i+1).toNat).length := by simp; omega
    have e : (l.take (i+1).toNat)[i.toNat] = (l'.take (i+1).toNat)[i.toNat] := by
      simp only [ht]
    simpa using e
  have hm : l'[i.toNat] ∈ l'.take (i+1).toNat := by
    have hb : i.toNat < (l'.take (i+1).toNat).length := by simp; omega
    simpa using List.getElem_mem hb
  rw [nth, if_pos ok.1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact ⟨ok, nav ▸ at_i, (h.2.2.2.2.1.2.2 _).mp (List.mem_of_mem_take hm), h.2.2.2.2.2 _ hm⟩

section
declare module A <: PKEROM.CORR_ADV {-RO.RO.m, -RO.FRO.m, -CO1.pk, -CO1.sk,
  -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad} with glob RA

/-- FO_TT.ec, corr_preparepnp. The guessed index crosses key generation
on the left. This aligns the samplings without moving a global write
on the right. Gaudi assigns the two keys together and inlines a unit
adapter, so the first split is at 11/11. -/
theorem corr_preparepnp (mem : VariableAssignment)
    (A_count : ∀ (O <: RO.RO_T {-RA, -CO1.pk, -CO1.sk, -CO1.i, -CO1.bad, -CO1.queried, -CO1.counter}),
      hoare[ A(CO1(O)).find : §CO1.counter = 0 ==> §CO1.counter ≤ qHC ])
    (A_ll : ∀ (H0 <: Hash {-RA}), islossless H0.get → islossless A(H0).find) :
    Pr[ PAPC.Guess((Logged A)).main (()) @ &mem :
      phi §allGlobals (§res).2 ∧ (§res).1 = psi §allGlobals (§res).2 ] ≤
    Pr[ (Module.app DC1 RO.RO.asRO) () @ &mem : §res ] := by
  -- EC: byequiv => //. proc. swap {1} 2 -1.
  byequiv (_ : ={glob A} ==>
    (phi §allGlobals{1} (§res{1}).2 ∧ (§res{1}).1 = psi §allGlobals{1} (§res{1}).2) →
    §res{2})
  equiv_proc
  stmt_swap{1} 2 -1
  -- EC: inline {1} 2; inline {2} 2; swap {2} 4 -3. inline {1} 4; inline {2} 5.
  stmt_inline{1} 0
  stmt_inline{1} 0
  stmt_inline{1} 1
  stmt_inline{2} 1
  stmt_inline{2} 1
  stmt_swap{1} 1 2
  -- EC: seq 13 14 : (={glob A,glob RO.RO,CO1.counter,CO1.pk,CO1.sk,CO1.queried} /\ ...).
  equiv_seq 11 11 : (={glob A} ∧ ={RO.RO.m, CO1.counter, CO1.pk, CO1.sk, CO1.queried} ∧
    (0 ≤ §CO1.i{2} ∧ §CO1.i{2} ≤ qHC) ∧ §CO1.bad{2} = false ∧
    §CO1.i{1} = -1 ∧ §CO1.queried{1} = [] ∧ §RO.RO.m{1} = FMap.empty ∧
    §CO1.counter{1} = 0 ∧ §i{1} = §CO1.i{2})
  · -- EC: by inline ;auto;smt(supp_drange).
    stmt_inline*; ec_auto; ec_prep
    exact ⟨rfl, fun a ha => (supp_dinter _ _ _).mp ha⟩
  -- EC: seq 1 1 : (={CO1.pk,CO1.sk} /\ i{1} = CO1.i{2} /\ ...).
  equiv_seq 1 1 : (={CO1.pk,CO1.sk} ∧ §i{1} = §CO1.i{2} ∧ §CO1.i{1} = -1 ∧
    Aligned §RO.RO.m{1} §RO.RO.m{2} §CO1.queried{1} §CO1.queried{2} §CO1.i{2} qHC ∧
    (((§CO1.queried{2}).length : ℤ) ≤ §CO1.i{2} → ={m1}))
  · -- EC: by call Corr_Adv_queryB.
    equiv_exists* §i{1}
    intro j
    equiv_call (Corr_Adv_queryB j A_count A_ll)
    -- Gaudi exposes the frame and the continuation of the call separately.
    equiv_skip
    intros; rename_i pre
    rcases pre with ⟨⟨ha, he, b, good, idx, empty, tbl, counter, eqi⟩, hj⟩
    refine ⟨⟨eqi.symm.trans hj, ⟨he.2.2.1, Prod.ext he.2.2.1 he.2.2.2.1⟩, ha, he,
      b, good, idx, empty, tbl, counter⟩, ?_⟩
    rintro r₁ g₁ r₂ g₂ ⟨ij,keys,len,bnd,idx,eq,nd,nd',le,le',dom,dom',get,res⟩
    refine ⟨keys,?_,idx,⟨len,bnd,eq,⟨le,nd,dom⟩,⟨le',nd',dom'⟩,get⟩,res⟩
    exact hj.trans ij.symm
  -- EC: seq 2 2 : (={CO1.pk,CO1.sk} /\ i{1} = CO1.i{2} /\ ...).
  -- The branch comparison is factored into last_query.
  equiv_seq 2 2 : (={CO1.pk,CO1.sk} ∧ §i{1} = §CO1.i{2} ∧ §CO1.i{1} = -1 ∧
    Aligned §RO.RO.m{1} §RO.RO.m{2} §CO1.queried{1} §CO1.queried{2} §CO1.i{2} (qHC+1))
  · equiv_exists* §i{1}
    intro j
    equiv_call (last_query j)
    ec_auto
  stmt_inline*
  simp only [phi, psi, failure]
  ec_auto; ec_prep
  refine ⟨(is_lossless_iff_expected _).mp randd_ll, ?_⟩
  rename_i h
  rintro a _ ⟨⟨msg, hin, he⟩, eq⟩
  obtain ⟨valid, fail, present, same⟩ := h.first_failure (inst := fun _ => Classical.propDecidable _)
    (fun z => some z ≠ dec sk₂ (enc (oget (m₁.get z)) pk₂ z)) ⟨msg, hin, he⟩ eq
  rw [if_pos valid, if_neg (not_not.mpr present), ← same]
  exact Ne.symm fail

variable [Countable randomness]

/-- FO_TT.ec, lines 744–777. The application of PAPC.PBound and
the cardinality calculation are factored into guess_log. -/
theorem corr_pnp (mem : VariableAssignment)
    (qHC_small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (O <: RO.RO_T {-RA, -CO1.pk, -CO1.sk, -CO1.i, -CO1.bad, -CO1.queried, -CO1.counter}),
      hoare[ A(CO1(O)).find : §CO1.counter = 0 ==> §CO1.counter ≤ qHC ])
    (A_ll : ∀ (H0 <: Hash {-RA}), islossless H0.get → islossless A(H0).find) :
    Pr[ Correctness_Adv1(RO.RO.asRO,A).main () @ &mem : phi §allGlobals §res ] ≤
      ((qHC : ℝ) + 1) * Pr[ Base.Correctness_Adv(BasePKE,B(A,RO.RO.asRO)).main () @ &mem : §res ] := by
  -- EC: rewrite /phi /psi /= => ->. rewrite -(corr_movetob ...). by apply corr_preparepnp.
  rw [guess_log, ← corr_movetob mem qHC_small A_count A_ll]
  have h := ge0_qHC
  exact mul_le_mul_of_nonneg_left (corr_preparepnp mem A_count A_ll) (by positivity)

/-- FO_TT.ec, lines 779–802. For any lossless, query-bounded adversary,
the TT failure probability is at most qHC + 1 times that of B in the base
game. Countability is used by Gaudi's eager-to-lazy oracle equivalence. -/
theorem correctness (mem : VariableAssignment)
    (qHC_small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (O <: RO.RO_T {-RA, -CO1.pk, -CO1.sk, -CO1.i, -CO1.bad, -CO1.queried, -CO1.counter}),
      hoare[ A(CO1(O)).find : §CO1.counter = 0 ==> §CO1.counter ≤ qHC ])
    (A_ll : ∀ (H0 <: Hash {-RA}), islossless H0.get → islossless A(H0).find) :
    Pr[ PKEROM.Correctness_Adv(RO.RO.asRO,TT,A).main () @ &mem : §res ] ≤
      ((qHC : ℝ) + 1) * Pr[ Base.Correctness_Adv(BasePKE,B(A,RO.RO.asRO)).main () @ &mem : §res ] := by
  -- EC: have := corr_pnp &m qHC_small A_count A_ll. have := corr_generalize &m.
  exact le_trans (corr_generalize mem) (corr_pnp mem qHC_small A_count A_ll)

end
end MLKEM.Security.Specification.FO_TT
