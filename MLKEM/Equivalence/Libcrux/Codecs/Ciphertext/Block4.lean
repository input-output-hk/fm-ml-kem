import MLKEM.Equivalence.Libcrux.Codecs.Ciphertext.BitWindow

namespace MLKEM.Equivalence.Libcrux.Layout
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing

theorem readBlock4 : Read 4 ops.deserialize_4 := by
  intro s f hs full
  have raw : vector.portable.serialize.deserialize_4 s
      ⦃ r => ∀ j < 16, r.elements.val[j]! = lane 4 (bits 8 4 (4*j) f) ⦄ := by
    unfold vector.portable.serialize.deserialize_4
    step as ⟨s0, hs0, _⟩
    obtain ⟨len0, data0⟩ := subSlice (xs := s.val) (fun j => octet (f j)) 0 4 hs0 (by omega) full
    step with read4 s0 (fun j => f (0+j)) len0 data0 as
      ⟨a0,
       e0, e1, e2, e3, e4, e5, e6, e7⟩
    step as ⟨s1, hs1, _⟩
    obtain ⟨len1, data1⟩ := subSlice (xs := s.val) (fun j => octet (f j)) 4 4 hs1 (by omega) full
    step with read4 s1 (fun j => f (4+j)) len1 data1 as
      ⟨a1,
       e8, e9, e10, e11, e12, e13, e14, e15⟩
    simp only [Aeneas.Std.uncurry, spec_ok, Array.make_val]
    intro j hj
    interval_cases j
    · rw [show 4*0 = 8*0+0 by decide, offset _ (by decide)]
      exact e0
    · rw [show 4*1 = 8*0+4 by decide, offset _ (by decide)]
      exact e1
    · rw [show 4*2 = 8*0+8 by decide, offset _ (by decide)]
      exact e2
    · rw [show 4*3 = 8*0+12 by decide, offset _ (by decide)]
      exact e3
    · rw [show 4*4 = 8*0+16 by decide, offset _ (by decide)]
      exact e4
    · rw [show 4*5 = 8*0+20 by decide, offset _ (by decide)]
      exact e5
    · rw [show 4*6 = 8*0+24 by decide, offset _ (by decide)]
      exact e6
    · rw [show 4*7 = 8*0+28 by decide, offset _ (by decide)]
      exact e7
    · rw [show 4*8 = 8*4+0 by decide, offset _ (by decide)]
      exact e8
    · rw [show 4*9 = 8*4+4 by decide, offset _ (by decide)]
      exact e9
    · rw [show 4*10 = 8*4+8 by decide, offset _ (by decide)]
      exact e10
    · rw [show 4*11 = 8*4+12 by decide, offset _ (by decide)]
      exact e11
    · rw [show 4*12 = 8*4+16 by decide, offset _ (by decide)]
      exact e12
    · rw [show 4*13 = 8*4+20 by decide, offset _ (by decide)]
      exact e13
    · rw [show 4*14 = 8*4+24 by decide, offset _ (by decide)]
      exact e14
    · rw [show 4*15 = 8*4+28 by decide, offset _ (by decide)]
      exact e15
  change vector.portable.deserialize_4 s ⦃ _ ⦄
  simp only [vector.portable.deserialize_4,
    SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
  apply spec_mono raw
  intro r h j hj
  rw [h _ hj, laneEq _ (by decide) _ (bound _ _ _ _)]

theorem writeBlock4 : Write 4 ops.serialize_4 := by
  intro v f hv hf
  have len : v.elements.val.length = 16 := by scalar_tac
  have full : ∀ i < v.elements.val.length, v.elements.val[i]! = lane 4 (f i) := by
    intro i hi
    rw [len] at hi
    exact asLane 4 (by decide) _ (hf i hi) _ (hv i hi)
  have raw : vector.portable.serialize.serialize_4 v
      ⦃ r => ∀ j < 2*4, r.val[j]! = octet (bits 4 8 (8*j) f) ⦄ := by
    unfold vector.portable.serialize.serialize_4
    step as ⟨s0, hs0, _⟩
    rw [Array.val_to_slice] at hs0
    obtain ⟨len0, data0⟩ := subSlice (xs := v.elements.val) (fun j => lane 4 (f j)) 0 8 hs0 (by omega) full
    step with write4 s0 (fun j => f (0+j)) len0 data0 as
      ⟨a0,
       e0, e1, e2, e3⟩
    step as ⟨s1, hs1, _⟩
    rw [Array.val_to_slice] at hs1
    obtain ⟨len1, data1⟩ := subSlice (xs := v.elements.val) (fun j => lane 4 (f j)) 8 8 hs1 (by omega) full
    step with write4 s1 (fun j => f (8+j)) len1 data1 as
      ⟨a1,
       e4, e5, e6, e7⟩
    simp only [Aeneas.Std.uncurry, spec_ok, Array.make_val]
    intro j hj
    interval_cases j
    · rw [show 8*0 = 4*0+0 by decide, offset _ (by decide)]
      exact e0
    · rw [show 8*1 = 4*0+8 by decide, offset _ (by decide)]
      exact e1
    · rw [show 8*2 = 4*0+16 by decide, offset _ (by decide)]
      exact e2
    · rw [show 8*3 = 4*0+24 by decide, offset _ (by decide)]
      exact e3
    · rw [show 8*4 = 4*8+0 by decide, offset _ (by decide)]
      exact e4
    · rw [show 8*5 = 4*8+8 by decide, offset _ (by decide)]
      exact e5
    · rw [show 8*6 = 4*8+16 by decide, offset _ (by decide)]
      exact e6
    · rw [show 8*7 = 4*8+24 by decide, offset _ (by decide)]
      exact e7
  obtain ⟨r,eq,hr⟩ := spec_imp_exists raw
  have out : ops.serialize_4 v = .ok r := by
    change vector.portable.serialize_4 v = _
    rw [vector.portable.serialize_4, eq, bind_ok]
    rfl
  rw [out,spec_ok]
  exact hr

theorem readBlock5 : Read 5 ops.deserialize_5 := by
  intro s f hs full
  have raw : vector.portable.serialize.deserialize_5 s
      ⦃ r => ∀ j < 16, r.elements.val[j]! = lane 5 (bits 8 5 (5*j) f) ⦄ := by
    unfold vector.portable.serialize.deserialize_5
    step as ⟨s0, hs0, _⟩
    obtain ⟨len0, data0⟩ := subSlice (xs := s.val) (fun j => octet (f j)) 0 5 hs0 (by omega) full
    step with read5 s0 (fun j => f (0+j)) len0 data0 as
      ⟨a0,
       e0, e1, e2, e3, e4, e5, e6, e7⟩
    step as ⟨s1, hs1, _⟩
    obtain ⟨len1, data1⟩ := subSlice (xs := s.val) (fun j => octet (f j)) 5 5 hs1 (by omega) full
    step with read5 s1 (fun j => f (5+j)) len1 data1 as
      ⟨a1,
       e8, e9, e10, e11, e12, e13, e14, e15⟩
    simp only [Aeneas.Std.uncurry, spec_ok, Array.make_val]
    intro j hj
    interval_cases j
    · rw [show 5*0 = 8*0+0 by decide, offset _ (by decide)]
      exact e0
    · rw [show 5*1 = 8*0+5 by decide, offset _ (by decide)]
      exact e1
    · rw [show 5*2 = 8*0+10 by decide, offset _ (by decide)]
      exact e2
    · rw [show 5*3 = 8*0+15 by decide, offset _ (by decide)]
      exact e3
    · rw [show 5*4 = 8*0+20 by decide, offset _ (by decide)]
      exact e4
    · rw [show 5*5 = 8*0+25 by decide, offset _ (by decide)]
      exact e5
    · rw [show 5*6 = 8*0+30 by decide, offset _ (by decide)]
      exact e6
    · rw [show 5*7 = 8*0+35 by decide, offset _ (by decide)]
      exact e7
    · rw [show 5*8 = 8*5+0 by decide, offset _ (by decide)]
      exact e8
    · rw [show 5*9 = 8*5+5 by decide, offset _ (by decide)]
      exact e9
    · rw [show 5*10 = 8*5+10 by decide, offset _ (by decide)]
      exact e10
    · rw [show 5*11 = 8*5+15 by decide, offset _ (by decide)]
      exact e11
    · rw [show 5*12 = 8*5+20 by decide, offset _ (by decide)]
      exact e12
    · rw [show 5*13 = 8*5+25 by decide, offset _ (by decide)]
      exact e13
    · rw [show 5*14 = 8*5+30 by decide, offset _ (by decide)]
      exact e14
    · rw [show 5*15 = 8*5+35 by decide, offset _ (by decide)]
      exact e15
  change vector.portable.deserialize_5 s ⦃ _ ⦄
  simp only [vector.portable.deserialize_5,
    SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
  apply spec_mono raw
  intro r h j hj
  rw [h _ hj, laneEq _ (by decide) _ (bound _ _ _ _)]

theorem writeBlock5 : Write 5 ops.serialize_5 := by
  intro v f hv hf
  have len : v.elements.val.length = 16 := by scalar_tac
  have full : ∀ i < v.elements.val.length, v.elements.val[i]! = lane 5 (f i) := by
    intro i hi
    rw [len] at hi
    exact asLane 5 (by decide) _ (hf i hi) _ (hv i hi)
  have raw : vector.portable.serialize.serialize_5 v
      ⦃ r => ∀ j < 2*5, r.val[j]! = octet (bits 5 8 (8*j) f) ⦄ := by
    unfold vector.portable.serialize.serialize_5
    step as ⟨s0, hs0, _⟩
    rw [Array.val_to_slice] at hs0
    obtain ⟨len0, data0⟩ := subSlice (xs := v.elements.val) (fun j => lane 5 (f j)) 0 8 hs0 (by omega) full
    step with write5 s0 (fun j => f (0+j)) len0 data0 as
      ⟨a0,
       e0, e1, e2, e3, e4⟩
    step as ⟨s1, hs1, _⟩
    rw [Array.val_to_slice] at hs1
    obtain ⟨len1, data1⟩ := subSlice (xs := v.elements.val) (fun j => lane 5 (f j)) 8 8 hs1 (by omega) full
    step with write5 s1 (fun j => f (8+j)) len1 data1 as
      ⟨a1,
       e5, e6, e7, e8, e9⟩
    simp only [Aeneas.Std.uncurry, spec_ok, Array.make_val]
    intro j hj
    interval_cases j
    · rw [show 8*0 = 5*0+0 by decide, offset _ (by decide)]
      exact e0
    · rw [show 8*1 = 5*0+8 by decide, offset _ (by decide)]
      exact e1
    · rw [show 8*2 = 5*0+16 by decide, offset _ (by decide)]
      exact e2
    · rw [show 8*3 = 5*0+24 by decide, offset _ (by decide)]
      exact e3
    · rw [show 8*4 = 5*0+32 by decide, offset _ (by decide)]
      exact e4
    · rw [show 8*5 = 5*8+0 by decide, offset _ (by decide)]
      exact e5
    · rw [show 8*6 = 5*8+8 by decide, offset _ (by decide)]
      exact e6
    · rw [show 8*7 = 5*8+16 by decide, offset _ (by decide)]
      exact e7
    · rw [show 8*8 = 5*8+24 by decide, offset _ (by decide)]
      exact e8
    · rw [show 8*9 = 5*8+32 by decide, offset _ (by decide)]
      exact e9
  obtain ⟨r,eq,hr⟩ := spec_imp_exists raw
  have out : ops.serialize_5 v = .ok r := by
    change vector.portable.serialize_5 v = _
    rw [vector.portable.serialize_5, eq, bind_ok]
    rfl
  rw [out,spec_ok]
  exact hr

end MLKEM.Equivalence.Libcrux.Layout
