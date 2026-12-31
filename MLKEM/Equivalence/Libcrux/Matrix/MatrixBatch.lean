import MLKEM.Equivalence.Libcrux.Matrix.MatrixReject

/-! A batch advances each unfinished stream independently. A final
write can overshoot 256, so compare only the retained prefix and prove
that the completion pass clamps all counts. -/

namespace MLKEM.Equivalence.Libcrux.Matrix
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

abbrev Slots := Arr I16 272#usize
abbrev Counts (k : Usize) := Arr Usize k
abbrev Buffers (k : Usize) := Arr Slots k
abbrev Batch (k n : Usize) := Arr (Arr U8 n) k
abbrev Work (k : Usize) := Counts k × Buffers k

def Holds (xs : List Coeff) (n : Usize) (a : Slots) : Prop :=
  min 256 n.val = min 256 xs.length ∧
  ((a.val.take n.val).map IScalar.val).take 256 = (values xs).take 256

theorem frozen {xs : List Coeff} {n : Usize} {a : Slots} (h : Holds xs n a)
    (hf : 256 ≤ n.val) (ys : List Coeff) : Holds (xs++ys) n a := by
  obtain ⟨len, eq⟩ := h
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  rw [eq, values, values, List.map_append, List.take_append_of_le_length (by simp; omega)]

theorem clamp {xs : List Coeff} {n : Usize} {a : Slots} (h : Holds xs n a)
    (hf : 256 ≤ n.val) : Holds xs 256#usize a := by
  obtain ⟨len, eq⟩ := h
  have v : (256#usize).val = 256 := by scalar_tac
  refine ⟨by rw [v]; omega, ?_⟩
  rw [← eq, v, ← List.map_take, ← List.map_take (l := a.val.take n.val), List.take_take,
    List.take_take, min_self, min_eq_left hf]

theorem grow {xs ys : List Coeff} {n m n' : Usize} {a a' : Slots} (h : Holds xs n a)
    (lt : n.val < 256) {s : Slice I16} (st : Stores ys s m) (hm : m.val ≤ 16)
    (hn : n'.val = n.val+m.val) (ha : a'.val = a.val.setSlice! n.val s.val) :
    Holds (xs++ys) n' a' := by
  obtain ⟨len, eq⟩ := h
  obtain ⟨sl, ml, sv⟩ := st
  have nx : n.val = xs.length := by omega
  have al : a.val.length = 272 := by scalar_tac
  rw [List.take_of_length_le (by rw [List.length_map, List.length_take]; omega),
    List.take_of_length_le (l := values xs) (by simp [values]; omega)] at eq
  refine ⟨by rw [List.length_append]; omega, ?_⟩
  have key : a'.val.take n'.val = a.val.take n.val ++ s.val.take m.val := by
    have le : s.val.length ≤ a.val.length-n.val := by omega
    rw [ha, hn]
    simp only [List.setSlice!, min_eq_left le, List.take_length, List.append_assoc]
    have L : (a.val.take n.val).length = n.val := by rw [List.length_take]; omega
    rw [List.take_append, L, Nat.add_sub_cancel_left, List.take_append_of_le_length (by omega),
      List.take_take, min_eq_right (show n.val ≤ n.val+m.val by omega)]
  rw [key, List.map_append, eq, sv]
  simp only [values, List.map_append]

variable {k size : Usize}

def Slot (i : Fin k.val) (xs : List Coeff) (a : Work k) : Prop :=
  Holds xs (atIdx a.1 i) (atIdx a.2 i)

def rest (i : Fin k.val) (a b : Work k) : Prop :=
  ∀ j, j ≠ i → atIdx a.1 j = atIdx b.1 j ∧ atIdx a.2 j = atIdx b.2 j

theorem chunks (rand : Batch k size) (i : Usize) (hi : i.val < k.val)
    (b : List UInt8) (hb : (atIdx rand ⟨i.val, hi⟩).val = b.map byte) (n : Usize)
    (hl : b.length = 24*n.val) (xs : List Coeff) (c : Counts k) (v : Buffers k)
    (start : Slot ⟨i.val, hi⟩ xs (c, v)) :
    sampling.sample_from_uniform_distribution_next_loop0_loop0 ops ⟨0#usize, n⟩ rand c v i
      ⦃ r => Slot ⟨i.val, hi⟩ (xs ++ scan b (8*n.val)) r ∧ rest ⟨i.val, hi⟩ r (c, v) ⦄ := by
  let ix : Fin k.val := ⟨i.val, hi⟩
  have sizeEq : size.val = 24*n.val := by
    rw [← (atIdx rand ix).property, hb, List.length_map, hl]
  let inv := fun j (a : Work k) => Slot ix (xs ++ scan b (8*j)) a ∧ rest ix a (c, v)
  unfold sampling.sample_from_uniform_distribution_next_loop0_loop0
  apply forRange n _ inv _ _ ⟨by simpa [scan] using start, fun _ _ => ⟨rfl, rfl⟩⟩
  · rintro r ⟨u, w⟩ _ _ hn h
    simp only [sampling.sample_from_uniform_distribution_next_loop0_loop0.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
  · rintro r r' ⟨u, w⟩ lt _ hn ⟨h, others⟩
    change Holds _ (atIdx u ix) (atIdx w ix) at h
    simp only [sampling.sample_from_uniform_distribution_next_loop0_loop0.body, hn,
      bind_ok, uncurry_apply_pair, readAt u i hi, constants.COEFFICIENTS_IN_RING_ELEMENT]
    let j := r.start.val
    let block := (b.drop (24*j)).take 24
    have bl : block.length = 24 := by
      unfold block j; rw [List.length_take, List.length_drop]; omega
    have cut : scan b (8*(j+1)) = scan b (8*j) ++ scan block 8 := by
      rw [show 8*(j+1) = 8*j+8 by omega, scanAdd _ _ _ (by unfold j; omega),
        show 3*(8*j) = 24*j by omega]
      unfold block
      rw [scanTake _ _ _ (by decide) (by rw [List.length_drop]; unfold j; omega)]
    split
    · simp only [readAt rand i hi, mutAt w i hi, bind_ok]
      step*
      rw [Array.val_to_slice] at s_post
      have sub : s.val = block.map byte := by
        rw [s_post, hb]
        simp only [List.slice, i3_post, Nat.add_sub_cancel_left, ← List.map_drop, ← List.map_take]
        rw [show i2.val = 24*j by unfold j; omega]
      have sl : s1.val.length = 16 := by scalar_tac
      step with reject block s sub bl s1 sl as ⟨m, t, st⟩
      have cap : m.val ≤ 16 := by
        have eq : m.val = (scan block 8).length := st.2.1
        rw [eq]; exact bound _ _
      step as ⟨n', hn'⟩
      step as ⟨u', hu'⟩
      subst u'
      refine ⟨_, rfl, ?_, ?_⟩
      · simp only [Slot, ix, atSet, if_true]
        rw [cut, ← List.append_assoc]
        exact grow h (by scalar_tac) st cap hn' (s1_post2 t)
      · intro l ne
        have neq : l.val ≠ i.val := fun e => ne (Fin.ext e)
        simp only [atSet, if_neg neq]
        exact others l ne
    · rw [spec_ok]
      refine ⟨_, rfl, ?_, others⟩
      change Holds (xs ++ scan b (8*(j+1))) (atIdx u ix) (atIdx w ix)
      rw [cut, ← List.append_assoc]
      exact frozen h (by scalar_tac) _

abbrev Stream (k : Usize) := Fin k.val → List Coeff

def All (xs : Stream k) (a : Work k) : Prop := ∀ j, Slot j (xs j) a

def Full (xs : Stream k) : Prop := ∀ j, 256 ≤ (xs j).length

theorem batchScan (rand : Batch k size) (n : Nat) (len : size.val = 24*n)
    (xs ys : Stream k) (c : Counts k) (v : Buffers k) (start : All xs (c, v))
    (bytes : ∀ i, ∃ b : List UInt8, (atIdx rand i).val = b.map byte ∧
      ys i = xs i ++ scan b (8*n)) :
    sampling.sample_from_uniform_distribution_next_loop0 ops ⟨0#usize, k⟩ rand c v
      ⦃ r => All ys r ⦄ := by
  let inv := fun j (a : Work k) =>
    Across j (fun i => Slot i (xs i) a) (fun i => Slot i (ys i) a)
  unfold sampling.sample_from_uniform_distribution_next_loop0
  apply forRange k _ inv _ _ (by intro i; simpa using start i)
  · rintro r ⟨u, w⟩ _ _ hn h
    simp only [sampling.sample_from_uniform_distribution_next_loop0.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, fun i => by simpa [i.isLt] using h i⟩
  · rintro r r' ⟨u, w⟩ lt _ hn h
    simp only [sampling.sample_from_uniform_distribution_next_loop0.body, hn, bind_ok, uncurry_apply_pair]
    step as ⟨m, hm⟩
    let i : Fin k.val := ⟨r.start.val, lt⟩
    obtain ⟨b, hb, hy⟩ := bytes i
    have L : b.length = 24*m.val := by
      have l := congrArg List.length hb
      rw [List.length_map, (atIdx rand i).property] at l
      omega
    have pre : Slot i (xs i) (u, w) := by simpa [i] using h i
    step with chunks rand r.start lt b hb m L (xs i) u w pre as ⟨u', w', post, other⟩
    refine ⟨_, rfl, ?_⟩
    apply acrossNext (i := r.start) lt h
    · change Slot i (ys i) (u', w')
      rw [hy, show n = m.val by omega]
      exact post
    · intro l ne
      obtain ⟨e₁, e₂⟩ := other l (fun e => ne (congrArg Fin.val e))
      simp only [Slot, e₁, e₂, and_self]

theorem checkFull (xs : Stream k) (c : Counts k) (v : Buffers k) (h : All xs (c, v)) :
    sampling.sample_from_uniform_distribution_next_loop1 ⟨0#usize, k⟩ c true
      ⦃ r => All xs (r.1, v) ∧ (r.2 = true ↔ Full xs) ∧ ∀ i, (atIdx r.1 i).val ≤ 256 ⦄ := by
  let inv := fun j (a : Counts k × Bool) => All xs (a.1, v) ∧
    (a.2 = true ↔ ∀ i : Fin k.val, i.val < j → 256 ≤ (xs i).length) ∧
    ∀ i : Fin k.val, i.val < j → (atIdx a.1 i).val ≤ 256
  unfold sampling.sample_from_uniform_distribution_next_loop1
  apply forRange k _ inv _ _ ⟨h, by simp, by simp⟩
  · rintro r ⟨u, d⟩ _ _ hn ⟨hu, hd, hc⟩
    simp only [sampling.sample_from_uniform_distribution_next_loop1.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, hu, ?_, fun i => hc i i.isLt⟩
    exact hd.trans ⟨fun f i => f i i.isLt, fun f i _ => f i⟩
  · rintro r r' ⟨u, d⟩ lt _ hn ⟨hu, hd, hc⟩
    simp only [sampling.sample_from_uniform_distribution_next_loop1.body, hn, bind_ok,
      constants.COEFFICIENTS_IN_RING_ELEMENT]
    step as ⟨val, hval⟩
    change val = atIdx u ⟨_, lt⟩ at hval
    rw [hval]
    let i : Fin k.val := ⟨r.start.val, lt⟩
    have cur : Holds (xs i) (atIdx u i) (atIdx v i) := hu i
    have len := cur.1
    dsimp only at hc hd
    split
    · have ge : 256 ≤ (atIdx u i).val := by scalar_tac
      have gy : 256 ≤ (xs i).length := by omega
      step as ⟨a, ha⟩
      subst a
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · intro j
        simp only [Slot, atSet]
        split
        · have e : j = i := Fin.ext (by assumption)
          subst j
          exact clamp cur ge
        · exact hu j
      · refine hd.trans ⟨fun f j hj => ?_, fun f j hj => f j (by omega)⟩
        by_cases e : j.val = r.start.val
        · exact (show j = i from Fin.ext e) ▸ gy
        · exact f j (by omega)
      · intro j hj
        simp only [atSet]
        split
        · scalar_tac
        · exact hc j (by omega)
    · have small : (atIdx u i).val < 256 := by scalar_tac
      rw [spec_ok]
      refine ⟨_, rfl, hu, ?_, ?_⟩
      · exact ⟨by simp, fun f => by have := f i (by simp [i]); omega⟩
      · intro j hj
        by_cases e : j.val = r.start.val
        · rw [show j = i from Fin.ext e]; exact small.le
        · exact hc j (by omega)

def Complete (xs : Stream k) (s : Bool × Work k) : Prop :=
  All xs s.2 ∧ (s.1 = true ↔ Full xs) ∧ ∀ i, (atIdx s.2.1 i).val ≤ 256

theorem batch (rand : Batch k size) (n : Nat) (len : size.val = 24*n)
    (xs ys : Stream k) (c : Counts k) (v : Buffers k) (start : All xs (c, v))
    (bytes : ∀ i, ∃ b : List UInt8, (atIdx rand i).val = b.map byte ∧
      ys i = xs i ++ scan b (8*n)) :
    sampling.sample_from_uniform_distribution_next ops rand c v ⦃ r => Complete ys r ⦄ := by
  unfold sampling.sample_from_uniform_distribution_next
  step with batchScan rand n len xs ys c v start bytes as ⟨u, w, hw⟩
  step with checkFull ys u w hw as ⟨u', d, hu, hd, hc⟩
  exact ⟨hu, hd, hc⟩

end MLKEM.Equivalence.Libcrux.Matrix
