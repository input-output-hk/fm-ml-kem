import MLKEM.Security.Specification.FO_TT.Correctness.QueryInvariant

/-! FO_TT.ec, Corr_Adv_queryB. Invariants on the eager oracle table and
query log before and after the selected index. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt.EC
variable {plaintext randomness : Type} [DecidableEq plaintext]

def LogOK (m : FMap plaintext randomness) (l : List plaintext) (n : ℤ) : Prop :=
  (l.length : ℤ) ≤ n ∧ l.Nodup ∧ ∀ x, x ∈ l ↔ FMap.dom m x

def Before (m : FMap plaintext randomness) (l : List plaintext) (n i limit : ℤ) : Prop :=
  LogOK m l n ∧ 0 ≤ i ∧ i ≤ limit ∧ (l.length : ℤ) ≤ i

def After (m m' : FMap plaintext randomness) (l l' : List plaintext)
    (n n' i limit : ℤ) : Prop :=
  LogOK m l n ∧ LogOK m' l' n' ∧ 0 ≤ i ∧ i ≤ limit ∧
  i < (l.length : ℤ) ∧ i < (l'.length : ℤ) ∧
  l.take (i+1).toNat = l'.take (i+1).toNat ∧
  ∀ x ∈ l'.take (i+1).toNat, FMap.get m x = FMap.get m' x

variable {m m' : FMap plaintext randomness} {l l' : List plaintext} {i n n' limit : ℤ}

omit [DecidableEq plaintext] in
theorem LogOK.tick (h : LogOK m l n) : LogOK m l (n+1) :=
  ⟨le_trans h.1 (by omega), h.2⟩

theorem LogOK.record (h : LogOK m l n) {x : plaintext} (hx : x ∉ l) (y : randomness) :
    LogOK (FMap.set m x y) (l ++ [x]) (n+1) := by
  refine ⟨by simpa using h.1, List.nodup_append_comm.mpr (by simp [hx, h.2.1]), ?_⟩
  intro z
  simp [FMap.mem_set, h.2.2 z]

omit [DecidableEq plaintext] in
theorem Before.tick (h : Before m l n i limit) : Before m l (n+1) i limit :=
  ⟨h.1.tick, h.2⟩

theorem Before.record (h : Before m l n i limit) {x : plaintext} (hx : x ∉ l)
    (hi : (l.length : ℤ) ≠ i) (y : randomness) :
    Before (FMap.set m x y) (l ++ [x]) (n+1) i limit := by
  refine ⟨h.1.record hx y, h.2.1, h.2.2.1, ?_⟩
  have := h.2.2.2
  simp; omega

theorem Before.hit (h : Before m l n i limit) {x : plaintext} (hx : x ∉ l)
    (hi : (l.length : ℤ) = i) (y : randomness) :
    After (FMap.set m x y) (FMap.set m x y) (l ++ [x]) (l ++ [x]) (n+1) (n+1) i limit := by
  have hr := h.1.record hx y
  exact ⟨hr, hr, h.2.1, h.2.2.1, by simp [← hi], by simp [← hi], rfl, fun _ _ => rfl⟩

theorem Before.repeat_ne (h : Before m l n i limit) {x : plaintext} (hx : x ∈ l) :
    GaudisCrypt.EC.find (fun a => decide (a = x)) l ≠ i := by
  rw [QueryInv.find_eq_idxOf]
  have := h.2.2.2
  have := List.idxOf_lt_length_iff.mpr hx
  omega

theorem After.symm (h : After m m' l l' n n' i limit) :
    After m' m l' l n' n i limit := by
  rcases h with ⟨a,b,c,d,e,f,g,j⟩
  exact ⟨b,a,c,d,f,e,g.symm,fun x hx => (j x (by rwa [← g])).symm⟩

theorem After.tick (h : After m m' l l' n n' i limit) :
    After m m' l l' (n+1) n' i limit :=
  ⟨h.1.tick,h.2⟩

theorem After.record (h : After m m' l l' n n' i limit) {x : plaintext}
    (hx : x ∉ l) (y : randomness) :
    After (FMap.set m x y) m' (l ++ [x]) l' (n+1) n' i limit := by
  rcases h with ⟨a,b,c,d,e,f,g,j⟩
  refine ⟨a.record hx y,b,c,d,by simp; omega,f,?_,?_⟩
  · rw [List.take_append_of_le_length (by omega : (i+1).toNat ≤ l.length), g]
  intro z hz
  have ne : z ≠ x := by
    rintro rfl
    rw [← g] at hz
    exact hx (List.mem_of_mem_take hz)
  rw [FMap.get_set_neqE _ _ _ _ ne, j z hz]

end MLKEM.Security.Specification.FO_TT
