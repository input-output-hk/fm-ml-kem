import Zswap.Security.Specification.FO_UU.Oracles.EagerGame

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [DecidableEq plaintext]
  {key K : Type} (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))


/-! FO_UU.ec 760–795, 812–880. The ciphertext list records one value
per queried ciphertext. A valid ciphertext gets the second oracle's value
for its preimage. Any other ciphertext gets the rejection table's value.
This pointwise formulation also covers unseen ciphertexts via none. -/

noncomputable def c2m (c : ciphertext) (sk : pkey × skey) : Option plaintext := dec sk.2 c
noncomputable def oc2m (c : ciphertext) (sk : pkey × skey) := oget (c2m c sk)
noncomputable def m2c (m : plaintext) (sk : pkey × skey) (f : plaintext → randomness) :=
  enc (f m) sk.1 m
def goodc (c : ciphertext) (sk : pkey × skey) (f : plaintext → randomness) : Prop :=
  c2m c sk ≠ none ∧ m2c (oc2m c sk) sk f = c

noncomputable def assoc (l : List (ciphertext × key)) (c : ciphertext) : Option key :=
  match l with
  | [] => none
  | (x,k) :: xs => if c = x then some k else assoc xs c

@[simp] theorem assoc_cons (l : List (ciphertext × key)) (c x : ciphertext) (k : key) :
    assoc ((x,k) :: l) c = if c = x then some k else assoc l c := by rw [assoc]

def consistent (sk : pkey × skey) (f : plaintext → randomness)
    (rf : FMap ciphertext key) (left right : FMap plaintext key) (l : List (ciphertext × key)) : Prop :=
  (l.map Prod.fst).Nodup ∧
  (∀ c, assoc l c = if goodc c sk f then FMap.get left (oc2m c sk) else FMap.get rf c) ∧
  (∀ m, FMap.dom left m → c2m (m2c m sk f) sk = some m) ∧
  (∀ m, FMap.dom right m → FMap.get left m = FMap.get right m)

theorem consistent_empty (sk : pkey × skey) (f : plaintext → randomness) :
    consistent sk f (FMap.empty : FMap ciphertext key) FMap.empty FMap.empty [] := by
  simp [consistent, assoc, FMap.mem_empty]

theorem assoc_none (l : List (ciphertext × key)) (c : ciphertext) :
    assoc l c = none ↔ c ∉ l.map Prod.fst := by
  induction l with
  | nil => simp [assoc]
  | cons p l ih =>
    obtain ⟨x,k⟩ := p
    by_cases h : c = x <;> simp [h, ih]

variable {sk : pkey × skey} {f : plaintext → randomness} {rf : FMap ciphertext key}
  {left right : FMap plaintext key} {l : List (ciphertext × key)}

theorem consistent_reject (h : consistent sk f rf left right l) (c : ciphertext) (k : key)
    (hc : ¬goodc c sk f) (hn : assoc l c = none) :
    consistent sk f (FMap.set rf c k) left right ((c,k) :: l) := by
  -- EC: smt(get_setE mem_set assoc_cons assocTP mapP).
  refine ⟨List.nodup_cons.mpr ⟨(assoc_none _ _).mp hn,h.1⟩, ?_, h.2.2⟩
  intro x
  rw [assoc_cons, FMap.get_setE, h.2.1]
  split <;> grind

theorem consistent_accept (h : consistent sk f rf left right l) (c : ciphertext) (k : key)
    (hc : goodc c sk f) (hn : assoc l c = none) :
    consistent sk f rf (FMap.set left (oc2m c sk) k) right ((c,k) :: l) := by
  -- EC: good c ... smt(get_setE mem_set assoc_cons assocTP mapP).
  have e := h.2.1 c
  rw [if_pos hc, hn] at e
  refine ⟨List.nodup_cons.mpr ⟨(assoc_none _ _).mp hn,h.1⟩, ?_, ?_, ?_⟩
  · intro x
    rw [assoc_cons, FMap.get_setE, h.2.1]
    have inj : goodc x sk f → oc2m x sk = oc2m c sk → x = c :=
      fun hx he => hx.2.symm.trans (by rw [he, hc.2])
    grind
  · intro m hm
    rw [FMap.mem_set] at hm
    have hc' : c2m c sk = some (oc2m c sk) := by
      unfold oc2m
      cases he : c2m c sk with
      | none => exact (hc.1 he).elim
      | some m => rfl
    have := hc.2
    have := h.2.2.1 m
    grind
  · intro m hm
    rw [FMap.get_setE]
    have := h.2.2.2 m hm
    grind [FMap.domE]


omit [DecidableEq plaintext] in
theorem decode_enc (m : plaintext) (hm : c2m (m2c m sk f) sk = some m) :
    goodc (m2c m sk f) sk f ∧ oc2m (m2c m sk f) sk = m := by
  simp [goodc, oc2m, hm, oget]

theorem consistent_hit (h : consistent sk f rf left right l) (m : plaintext)
    (hm : c2m (m2c m sk f) sk = some m) :
    assoc l (m2c m sk f) = FMap.get left m := by
  obtain ⟨hg,ho⟩ := decode_enc m hm
  rw [h.2.1, if_pos hg, ho]

theorem consistent_record (h : consistent sk f rf left right l) (m : plaintext) (k : key)
    (hk : FMap.get left m = some k) :
    consistent sk f rf left (FMap.set right m k) l := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  intro x hx
  rw [FMap.mem_set] at hx
  rw [FMap.get_setE]
  have := h.2.2.2 x
  grind

/-- FO_UU.ec 904–935. If m was already sampled by decryption, reuse
the recorded key. Otherwise the same fresh draw enters both tables. -/
theorem consistent_query [Inhabited key] (h : consistent sk f rf left right l) (m : plaintext) (k : key)
    (hm : c2m (m2c m sk f) sk = some m) :
    let c := m2c m sk f
    let a := if ¬FMap.dom left m then FMap.set left m k else left
    let v := if assoc l c ≠ none then oget (assoc l c) else k
    let b := if ¬FMap.dom right m then FMap.set right m v else right
    let l' := if ¬FMap.dom right m ∧ assoc l c = none then (c,k) :: l else l
    consistent sk f rf a b l' ∧ FMap.get a m = FMap.get b m := by
  obtain ⟨hg,ho⟩ := decode_enc m hm
  have hc := consistent_hit h m hm
  dsimp only
  by_cases hr : FMap.dom right m
  · have eq := h.2.2.2 m hr
    have hl : FMap.dom left m := by simpa [FMap.domE, eq] using hr
    simp [hr,hl,eq,h]
  by_cases hl : FMap.dom left m
  · have he : FMap.get left m ≠ none := by simpa [FMap.domE] using hl
    have hv : FMap.get left m = some (oget (FMap.get left m)) := by
      cases hget : FMap.get left m with
      | none => exact (he hget).elim
      | some v => rfl
    simp only [hr,hl,hc,he,if_true,if_false,not_false_eq_true,not_true_eq_false,
      ne_eq, and_false, FMap.get_setE]
    exact ⟨consistent_record h m _ hv, hv⟩
  · have hn : assoc l (m2c m sk f) = none := by simpa [hc,FMap.domE] using hl
    have ha := consistent_accept h _ k hg hn
    rw [ho] at ha
    simp [hl,hr,hn]
    exact consistent_record (left := FMap.set left m k) (l := (m2c m sk f,k) :: l) ha m k (by simp)

end Zswap.Security.Specification.FO_UU
