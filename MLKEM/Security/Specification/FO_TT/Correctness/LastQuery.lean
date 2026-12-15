import MLKEM.Security.Specification.FO_TT.Correctness.QueryBound
import MLKEM.Security.Specification.FO_TT.Correctness.GuessLog

/-! FO_TT.ec, corr_preparepnp. The last query may be on different
messages only once the shared prefix has already been completed. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC

section
variable {α β : Type} [DecidableEq α]

def Aligned (m m' : FMap α β) (l l' : List α) (i limit : ℤ) : Prop :=
  ((l.length : ℤ) ≤ i ↔ (l'.length : ℤ) ≤ i) ∧
  (0 ≤ i ∧ i ≤ limit) ∧
  l.take (i+1).toNat = l'.take (i+1).toNat ∧
  LogOK m l limit ∧ LogOK m' l' limit ∧
  ∀ x ∈ l'.take (i+1).toNat, FMap.get m x = FMap.get m' x

def putQuery (m : FMap α β) (x : α) (r : β) :=
  if ¬FMap.dom m x then FMap.set m x r else m

def addQuery (l : List α) (x : α) := if x ∈ l then l else l ++ [x]

variable {m m' : FMap α β} {l l' : List α} {i limit : ℤ}

theorem LogOK.next (h : LogOK m l limit) (x : α) (r : β) :
    LogOK (putQuery m x r) (addQuery l x) (limit+1) := by
  by_cases hx : x ∈ l
  · simpa only [putQuery, addQuery, if_pos hx, if_neg (not_not.mpr ((h.2.2 _).mp hx))] using h.tick
  · simpa only [putQuery, addQuery, if_neg hx, if_pos (mt (h.2.2 _).mpr hx)] using h.record hx r

theorem Aligned.extend (h : Aligned m m' l l' i limit) (x x' : α) (r : β)
    (same : (l'.length : ℤ) ≤ i → x = x') :
    Aligned (putQuery m x r) (putQuery m' x' r) (addQuery l x) (addQuery l' x') i (limit+1) := by
  rcases h with ⟨le,⟨lo,hi⟩,eq,h₁,h₂,get⟩
  have n₁ := h₁.next x r
  have n₂ := h₂.next x' r
  by_cases early : (l'.length : ℤ) ≤ i
  · have := le.mpr early
    rw [List.take_of_length_le (by omega : l.length ≤ (i+1).toNat),
        List.take_of_length_le (by omega : l'.length ≤ (i+1).toNat)] at eq
    subst l'
    have hm : m = m' := by
      apply (FMap.fmap_eqP _ _).mp
      intro a
      by_cases ha : a ∈ l
      · exact get a (by rwa [List.take_of_length_le (by omega : l.length ≤ (i+1).toNat)])
      · have hnot := mt (h₁.2.2 a).mpr ha
        have hnot' := mt (h₂.2.2 a).mpr ha
        simp only [FMap.domE, not_not] at hnot hnot'
        rw [hnot,hnot']
    subst m'
    have := same early
    subst x'
    exact ⟨Iff.rfl,⟨lo,by omega⟩,rfl,n₁,n₂,fun _ _ => rfl⟩
  have late : ¬ (l.length : ℤ) ≤ i := mt le.mp early
  have cut {t : List α} (z : α) (ht : ¬ (t.length : ℤ) ≤ i) :
      (addQuery t z).take (i+1).toNat = t.take (i+1).toNat := by
    unfold addQuery
    split
    · rfl
    · exact List.take_append_of_le_length (by omega)
  have old {t : List α} {f : FMap α β} (ok : LogOK f t limit) (z a : α) (ha : a ∈ t) :
      FMap.get (putQuery f z r) a = FMap.get f a := by
    unfold putQuery
    split
    · rename_i hn
      apply FMap.get_set_neqE
      rintro rfl
      exact hn ((ok.2.2 _).mp ha)
    · rfl
  refine ⟨?_,⟨lo,by omega⟩,?_,n₁,n₂,?_⟩
  · unfold addQuery; split_ifs <;> (try simp only [List.length_append, List.length_cons, List.length_nil]) <;> omega
  · rw [cut _ late, cut _ early, eq]
  · intro a ha
    rw [cut _ early] at ha
    rw [old h₁ _ _ (List.mem_of_mem_take (eq.symm ▸ ha)), old h₂ _ _ (List.mem_of_mem_take ha)]
    exact get a ha

theorem Aligned.extend_to (h : Aligned m m' l l' i limit) (x x' : α) (r : β)
    {f f' : FMap α β} {q q' : List α}
    (same : (l'.length : ℤ) ≤ i → x = x')
    (h₁ : f = putQuery m x r) (h₂ : f' = putQuery m' x' r)
    (h₃ : q = addQuery l x) (h₄ : q' = addQuery l' x') :
    Aligned f f' q q' i (limit+1) := by
  subst f f' q q'
  exact h.extend x x' r same

end
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))

-- EC: sp;if{1};if{1};if{2};if{2}; inline*;auto => /> *;do split ...
-- Factor the map and list calculations shared by all branches into
-- Aligned.extend. The local budget covers the sixteen branch pairs.
theorem last_query (j : ℤ) :
    equiv[ CO1(RO.RO.asRO).get (x) ~ CO1(RO.RO.asRO).get (x) :
      ={CO1.pk, CO1.sk} ∧ §CO1.i{1} = -1 ∧ §CO1.i{2} = j ∧
      Aligned §RO.RO.m{1} §RO.RO.m{2} §CO1.queried{1} §CO1.queried{2} §CO1.i{2} qHC ∧
      (((§CO1.queried{2}).length : ℤ) ≤ §CO1.i{2} → ={x}) ==>
      ={CO1.pk, CO1.sk} ∧ §CO1.i{1} = -1 ∧ §CO1.i{2} = j ∧
      Aligned §RO.RO.m{1} §RO.RO.m{2} §CO1.queried{1} §CO1.queried{2} §CO1.i{2} (qHC+1) ] := by
  equiv_proc
  stmt_inline*; stmt_sp; stmt_wp
  stmt_if{1} <;> stmt_if{1} <;> stmt_if{2} <;> stmt_if{2}
  all_goals ec_auto; ec_prep
  all_goals try ((try unfold GaudisCrypt.EC.find at *); omega)
  all_goals try (refine ⟨(is_lossless_iff_expected _).mp randd_ll, ?_⟩; intro a _)
  all_goals
    try simp only [not_not] at *
    refine Aligned.extend_to (m := m₁) (m' := m₂) (l := queried₁) (l' := queried₂)
      ?_ x₁ x₂ a ?_ ?_ ?_ ?_ ?_
    all_goals
      first
      | assumption
      | rfl
      | (unfold addQuery; split <;> first | rfl | contradiction)
      | (unfold putQuery; split <;> first | rfl | grind [Aligned, LogOK])
end MLKEM.Security.Specification.FO_TT
