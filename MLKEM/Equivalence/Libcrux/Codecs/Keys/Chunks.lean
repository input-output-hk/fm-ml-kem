import MLKEM.Equivalence.Libcrux.Codecs.Keys.Lanes

/-! Iteration over enumerated slices. At step i the unconsumed chunks
are those of the original input after dropping i whole chunks. The same
argument handles blocks within a polynomial and polynomials within a key. -/

namespace MLKEM.Equivalence.Libcrux.Portable
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Packing
abbrev RE := polynomial.PolynomialRingElement PV

abbrev Enum := core.iter.adapters.enumerate.Enumerate
abbrev Iterator := core.iter.traits.iterator.Iterator
abbrev Chunks := core.slice.iter.ChunksExact U8
abbrev chunksIt := core.iter.traits.iterator.IteratorChunksExact U8
abbrev EnumFlow (I α : Type) := ControlFlow (Enum I × α) α

def each {I X α : Type} (it : Iterator I X)
    (f : Usize → X → Enum I → α → Result (EnumFlow I α))
    : Enum I × α → Result (EnumFlow I α) := fun (iter, v) => do
  let (o, r) ← core.iter.adapters.enumerate.IteratorEnumerate.next it iter
  match o with
  | none => .ok (.done v)
  | some pair =>
    let (i,x) := pair
    f i x r v

theorem enumerate {I X α : Type} (it : Iterator I X)
    (n : Nat) (hn : n ≤ 64) (items : Nat → I → Prop) (read : Nat → X → Prop)
    (next : ∀ i w, i < n → items i w → ∃ x w',
      it.next w = .ok (some x, w') ∧ read i x ∧ items (i+1) w')
    (stop : ∀ w, items n w → ∃ w', it.next w = .ok (none, w'))
    (w : I) (hw : items 0 w) (inv : Nat → α → Prop) (a : α) (ha : inv 0 a)
    (f : Usize → X → Enum I → α → Result (EnumFlow I α))
    (advance : ∀ (i : Usize) x r v, i.val < n → read i.val x → inv i.val v →
      f i x r v ⦃ out => ∃ y, out = .cont (r, y) ∧ inv (i.val+1) y ⦄) :
    loop (each it f) (⟨w, 0#usize⟩, a) ⦃ b => inv n b ⦄ := by
  apply loop.spec_decr_nat (measure := fun p : Enum I × α => n - p.1.count.val)
    (inv := fun p => p.1.count.val ≤ n ∧ items p.1.count.val p.1.iter ∧ inv p.1.count.val p.2)
  · rintro ⟨⟨u,i⟩,v⟩ ⟨hi, hu, hv⟩
    simp only [each, core.iter.adapters.enumerate.IteratorEnumerate.next] at *
    by_cases h : i.val < n
    · obtain ⟨x, u', eq, hx, hu'⟩ := next i.val u h hu
      simp only [eq, bind_ok, uncurry_apply_pair]
      have inc : i + 1#usize ⦃ j => j.val = i.val+1 ⦄ := by step; assumption
      obtain ⟨j, hj, hj'⟩ := spec_imp_exists inc
      obtain ⟨_, hf, y, rfl, hy⟩ := spec_imp_exists (advance i x ⟨u',j⟩ v h hx hv)
      simp only [hj, bind_ok, uncurry_apply_pair]
      rw [hf, spec_ok]
      simp only [hj']
      exact ⟨⟨by omega, hu', hy⟩, by omega⟩
    · have h' : i.val = n := by omega
      rw [h'] at hu hv
      obtain ⟨_,eq⟩ := stop u hu
      simp only [eq, bind_ok, uncurry_apply_pair, spec_ok]
      exact hv
  · simpa using And.intro hw ha

def remaining (s : Slice U8) (w : Usize) (hw : 0 < w.val) (i : Nat) (u : Chunks) : Prop :=
  u.chunks.map Slice.val = (List.toChunksExact w.val hw (s.val.drop (w.val*i))).1

theorem makeChunks (s : Slice U8) (w : Usize) (hw : 0 < w.val) :
    core.slice.Slice.chunks_exact s w ⦃ r => remaining s w hw 0 r ⦄ := by
  unfold core.slice.Slice.chunks_exact
  rw [dif_pos hw]
  simp only [spec_ok, remaining, Nat.mul_zero, List.drop_zero]
  rw [List.map_map]
  simp only [Function.comp_def, Slice.from_val]
  exact List.unattach_attach

def ChunkReads (b : Nat → Nat) (off : Nat) (s : Slice U8) : Prop :=
  ∀ j : Nat, j < s.val.length → s.val[j]!.val = b (off+j)

theorem chunksBy {α : Type} (b : Nat → Nat) (off n : Nat) (hn : n ≤ 64)
    (s : Slice U8) (w : Usize) (hw : 0 < w.val) (hs : s.val.length = w.val*n)
    (hr : ChunkReads b off s) (u : Chunks) (hu : remaining s w hw 0 u)
    (inv : Nat → α → Prop) (a : α) (ha : inv 0 a)
    (f : Usize → Slice U8 → Enum Chunks → α → Result (EnumFlow Chunks α))
    (advance : ∀ (i : Usize) x r v, i.val < n → (x : Slice U8).val.length = w.val →
      ChunkReads b (off+w.val*i.val) x → inv i.val v →
      f i x r v ⦃ out => ∃ y, out = .cont (r, y) ∧ inv (i.val+1) y ⦄) :
    loop (each chunksIt f) (⟨u, 0#usize⟩, a) ⦃ z => inv n z ⦄ := by
  apply enumerate chunksIt n hn (remaining s w hw)
    (fun i x => x.val.length = w.val ∧ ChunkReads b (off+w.val*i) x) _ _ u hu inv a ha f
    (fun i x r v h h₁ => advance i x r v h h₁.1 h₁.2)
  · rintro i ⟨xs, rem⟩ hi h
    have le := Nat.mul_le_mul_left w.val hi
    rw [Nat.mul_succ] at le
    unfold remaining at h
    rw [List.toChunksExact, dif_neg (by rw [List.length_drop]; omega)] at h
    cases xs with
    | nil => contradiction
    | cons x xs =>
      simp only [List.drop_drop] at h
      have h := List.cons.inj h
      refine ⟨x, ⟨xs, rem⟩, rfl, ⟨?_, ?_⟩, ?_⟩
      · rw [h.1, List.length_take, List.length_drop]; omega
      · intro j hj
        have hlen : j < w.val := by rw [h.1, List.length_take] at hj; omega
        have hslice : x.val = s.val.slice (w.val*i) (w.val*i+w.val) := by
          simp [List.slice, h.1]
        rw [sliceGet hslice (by omega) j (by omega), hr _ (by omega), Nat.add_assoc]
      · unfold remaining
        rw [Nat.mul_succ]
        exact h.2
  · rintro ⟨xs,rem⟩ h
    unfold remaining at h
    rw [List.toChunksExact, dif_pos (by rw [List.length_drop, hs]; omega)] at h
    cases xs
    · exact ⟨_,rfl⟩
    · contradiction

variable [Params]

theorem chunks {α : Type} (b : PKVec) (off n : Nat) (hn : n ≤ 16)
    (s : Slice U8) (w : Usize) (hw : 0 < w.val) (hs : s.val.length = w.val*n)
    (hr : Reads b off s) (u : Chunks) (hu : remaining s w hw 0 u)
    (inv : Nat → α → Prop) (a : α) (ha : inv 0 a)
    (f : Usize → Slice U8 → Enum Chunks → α → Result (EnumFlow Chunks α))
    (advance : ∀ (i : Usize) x r v, i.val < n → (x : Slice U8).val.length = w.val →
      Reads b (off+w.val*i.val) x → inv i.val v →
      f i x r v ⦃ out => ∃ y, out = .cont (r, y) ∧ inv (i.val+1) y ⦄) :
    loop (each chunksIt f) (⟨u, 0#usize⟩, a) ⦃ z => inv n z ⦄ := by
  exact chunksBy (input b) off n (by omega) s w hw hs hr u hu inv a ha f advance

end MLKEM.Equivalence.Libcrux.Portable
