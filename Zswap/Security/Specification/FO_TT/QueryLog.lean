import GaudisCrypt.Lib.EC.FMap
import GaudisCrypt.Lib.EC.FSet
import GaudisCrypt.Logic.ECAutoStrict

/-! FO_TT.ec, lines 7–67. Finite-map operations for the query log. -/

set_option ec.strict true
namespace Zswap.Security.Specification.FO_TT
open GaudisCrypt.EC
variable {α β : Type} [DecidableEq α]

theorem perm_eq_set (m : FMap α β) (l : List α) (x : α) (y : β)
    (h : l.Perm (FSet.elems (FMap.fdom m))) (fresh : x ∉ l) :
    (l ++ [x]).Perm (FSet.elems (FMap.fdom (FMap.set m x y))) := by
  -- EC: rewrite fdom_set setUE /= elems_fset1 /=.
  rw [FMap.fdom_set]
  have hx : x ∉ FMap.fdom m := by
    simpa [FSet.elems] using (mt (h.mem_iff (a := x)).mpr fresh)
  -- EC: have := oflistK (elems (fdom m) ++ [x]); rewrite undup_id.
  exact (List.perm_append_comm.trans (h.cons x)).trans (Finset.toList_insert hx).symm

theorem card_set (m : FMap α β) (x : α) (y : β) (n : ℤ)
    (cardn : ((FMap.fdom m).card : ℤ) = n) :
    ((FMap.fdom (FMap.set m x y)).card : ℤ) ≤ n + 1 := by
  -- EC: rewrite fdom_set setUE /= elems_fset1 /=. ... by apply fcard_oflist.
  rw [← cardn, FMap.fdom_set]
  exact_mod_cast Finset.card_insert_le _ _

theorem card_set_bnd (m : FMap α β) (x : α) (y : β) :
    ((FMap.fdom (FMap.set m x y)).card : ℤ) ≤ (FMap.fdom m).card + 1 :=
  card_set m x y _ rfl

omit [DecidableEq α] in
theorem find_map (l : List α) (f : α → β) (P : β → Bool) :
    GaudisCrypt.EC.find P (l.map f) = GaudisCrypt.EC.find (fun x => P (f x)) l := by
  -- EC: by move => l f p; elim l;smt().
  unfold GaudisCrypt.EC.find
  rw [List.findIdx_map]; rfl

variable [Inhabited β]

noncomputable def bindings (m : FMap α β) : List (α × β) :=
  (FSet.elems (FMap.fdom m)).map (fun a => (a, oget (FMap.get m a)))

/-- EC's local find returns a binding. List.find? is the same index lookup
by List.find?_eq_getElem?_findIdx. The library's FMap.find returns a key. -/
noncomputable def find (f : α → β → Bool) (m : FMap α β) : Option (α × β) :=
  (bindings m).find? fun p => f p.1 p.2

-- Factor the mapP and fdomP steps common to both cases.
theorem mem_bindings (m : FMap α β) (a : α) (b : β) :
    (a,b) ∈ bindings m ↔ FMap.get m a = some b := by
  simp only [bindings, FSet.elems, List.mem_map, Finset.mem_toList, FMap.mem_fdom,
    FMap.domE, Prod.mk.injEq, oget]
  cases h : FMap.get m a <;> simp [h]

theorem findP_Some (f : α → β → Bool) (m : FMap α β) (a : α) (b : β)
    (h : find f m = some (a,b)) : FMap.get m a = some b ∧ f a b := by
  -- EC: have := has_find P bindings. have /= := mapP ...
  exact ⟨(mem_bindings m a b).mp (List.mem_of_find?_eq_some h), List.find?_some (p := fun p : α × β => f p.1 p.2) h⟩

theorem findP_None (f : α → β → Bool) (m : FMap α β)
    (h : find f m = none) : ∀ a b, FMap.get m a = some b → ¬ f a b := by
  -- EC: by smt(List.hasPn fdomP).
  intro a b hab
  exact List.find?_eq_none.mp h (a,b) ((mem_bindings m a b).mpr hab)

end Zswap.Security.Specification.FO_TT
