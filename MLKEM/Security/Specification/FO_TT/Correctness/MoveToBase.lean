import MLKEM.Security.Specification.FO_TT.Correctness.QueryA

import MLKEM.Security.Specification.Gaudi.FramedCall

/-! FO_TT.ec, lines 424–490. Move from B to the base correctness game. -/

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

/-- EC's count/filter argument for the fallback message. If the list
covered the universe, its length would be at least the cardinality. -/
theorem fresh_head {α : Type} [Inhabited α] [DecidableEq α] [Fintype α]
    (l : List α) (h : l.length < Fintype.card α) :
    head default ((Finset.univ : Finset α).toList.filter (fun x => decide (x ∉ l))) ∉ l := by
  have he : ∃ x : α, x ∉ l := by
    by_contra! hmem
    have hu : l.toFinset = Finset.univ := by ext; simp [hmem]
    have hn := List.toFinset_card_le (l := l)
    rw [hu, Finset.card_univ] at hn
    omega
  obtain ⟨x,hx⟩ := he
  let L := (Finset.univ : Finset α).toList.filter (fun a => decide (a ∉ l))
  have hl : x ∈ L := by simp [L,hx]
  have hh : head default L ∈ L := by
    generalize L = t at *
    cases t with
    | nil => simp at hl
    | cons => simp [head]
  exact of_decide_eq_true (List.mem_filter.mp hh).2

variable [Countable randomness]
section
declare module A <: PKEROM.CORR_ADV {-RO.RO.m, -RO.FRO.m, -CO1.pk, -CO1.sk,
  -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad} with glob RA

/-- Use the stronger QueryInv throughout, including the last CO1.get.
The first call uses the invariant and count premises of Corr_Adv_queryA
before weakening its postcondition. The conditional's two cases use the
same fresh randomness as encryption in the base scheme. -/
theorem corr_movetob (mem : VariableAssignment)
    (qHC_small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (A_count : ∀ (O <: RO.RO_T {-RA, -CO1.pk, -CO1.sk, -CO1.i, -CO1.bad, -CO1.queried, -CO1.counter}),
      hoare[ A(CO1(O)).find : §CO1.counter = 0 ==> §CO1.counter ≤ qHC ])
    (_A_ll : ∀ (H0 <: Hash {-RA}), islossless H0.get → islossless A(H0).find) :
    Pr[ (Module.app DC1 RO.RO.asRO) () @ &mem : §res ] =
    Pr[ Base.Correctness_Adv(BasePKE,B(A,RO.RO.asRO)).main () @ &mem : §res ] := by
  -- EC: rewrite corr_movetob_ro corr_movetopke_ro. byequiv => //. proc.
  rw [corr_movetob_ro mem, corr_movetopke_ro mem]
  byequiv
  equiv_proc
  -- EC: call(_: true); 1: by sim.
  equiv_call (_ : ={sk,c} ==> ={res})
  · equiv_proc; ec_auto
  equiv_seq 1 1 : (={glob A} ∧ §pk{2} = §CO1.pk{1} ∧ §sk{2} = §CO1.sk{1})
  · stmt_inline*; ec_auto
  -- EC: inline {1} 1; inline {2} 2; inline {2} 1.
  stmt_inline{1} 0
  stmt_inline{2} 1
  stmt_inline{2} 0
  -- EC: seq 5 5 : (={RO.RO.m,glob CO1} /\ ...). Split before selecting m.
  equiv_seq 4 4 : (={RO.RO.m, CO1.counter, CO1.i, CO1.queried, CO1.bad, CO1.pk, CO1.sk} ∧
    §pk{2} = §CO1.pk{1} ∧ §sk{2} = §CO1.sk{1} ∧
    QueryInv §RO.RO.m{1} §CO1.queried{1} §CO1.i{1} §CO1.counter{1} ∧ §CO1.counter{1} ≤ qHC + 1)
  · equiv_seq 3 3 : (={RO.RO.m, CO1.counter, CO1.i, CO1.queried, CO1.bad, CO1.pk, CO1.sk} ∧
      §pk{2} = §CO1.pk{1} ∧ §sk{2} = §CO1.sk{1} ∧ §m0{1} = §m1{2} ∧
      QueryInv §RO.RO.m{1} §CO1.queried{1} §CO1.i{1} §CO1.counter{1} ∧ §CO1.counter{1} ≤ qHC)
    · -- EC: by inline *;wp;call (Corr_Adv_queryA);auto => />.
      stmt_inline*; stmt_wp
      have H := @A_count RO.LRO ⟨by fp_finite, by fp_disjoint⟩
      equiv_call_framed (prhlProc_and_hoare_left queryA_inv H)
      ec_auto; ec_prep
      refine ⟨⟨by assumption, QueryInv.init _⟩, ?_⟩
      grind
    · stmt_inline*; stmt_sp; stmt_wp
      stmt_if
      · ec_auto
      · -- EC: if; 1:by auto. The query is fresh.
        stmt_if
        · ec_auto
        · ec_auto; ec_prep
          refine ⟨?_, by omega⟩
          exact QueryInv.record (by assumption) (by assumption)
        · ec_auto; ec_prep
          refine ⟨?_, by omega⟩
          split
          · exact QueryInv.record_store (by assumption) (by assumption) (by assumption) _
          · exact QueryInv.record (by assumption) (by assumption)
      · -- EC: if; 1:by auto. Repeat of a logged message.
        stmt_if
        · ec_auto
        · ec_auto; ec_prep
          refine ⟨?_, by omega⟩
          split
          · apply QueryInv.store (QueryInv.tick (by assumption)) (by simp_all)
            rw [← QueryInv.find_eq_idxOf]; assumption
          · exact QueryInv.tick (by assumption)
        · ec_auto; ec_prep
          refine ⟨?_, by omega⟩
          exact QueryInv.tick (by assumption)
  · -- EC: inline *. wp;rnd;wp; auto => /> &2 Hs Hu Ht Hf r ?.
    stmt_inline*; stmt_wp; equiv_rnd; ec_auto; ec_prep
    rename_i count inv
    have short : queried₂.length < Fintype.card plaintext := by
      have := inv.1
      omega
    -- EC: case(0 <= CO1.i{2} && CO1.i{2} < size CO1.queried{2}).
    by_cases valid : 0 ≤ i₂ ∧ i₂ < (queried₂.length : ℤ)
    · simp [valid, (inv.selected valid).2, oget]
    · have hnot := fresh_head queried₂ short
      have hd : ¬ FMap.dom m₂ (head default ((Finset.univ : Finset plaintext).toList.filter
          (fun x => decide (x ∉ queried₂)))) := fun h => hnot (inv.2.2 _ h).1
      simp only [if_neg valid, if_pos hd, FMap.get_set_sameE, oget_some]
      simp
end
end MLKEM.Security.Specification.FO_TT
