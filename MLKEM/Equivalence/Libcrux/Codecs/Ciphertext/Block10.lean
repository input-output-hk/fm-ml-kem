import MLKEM.Equivalence.Libcrux.Codecs.Ciphertext.BitWindow

namespace MLKEM.Equivalence.Libcrux.Layout
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing

theorem readBlock10 : Read 10 ops.deserialize_10 := by
  intro s f hs full
  have raw : vector.portable.serialize.deserialize_10 s
      ⦃ r => ∀ j < 16, r.elements.val[j]! = lane 10 (bits 8 10 (10*j) f) ⦄ := by
    unfold vector.portable.serialize.deserialize_10
    step as ⟨s0, hs0, _⟩
    obtain ⟨len0, data0⟩ := subSlice (xs := s.val) (fun j => octet (f j)) 0 10 hs0 (by omega) full
    step with read10 s0 (fun j => f (0+j)) len0 data0 as
      ⟨a0,
       e0, e1, e2, e3, e4, e5, e6, e7⟩
    step as ⟨s1, hs1, _⟩
    obtain ⟨len1, data1⟩ := subSlice (xs := s.val) (fun j => octet (f j)) 10 10 hs1 (by omega) full
    step with read10 s1 (fun j => f (10+j)) len1 data1 as
      ⟨a1,
       e8, e9, e10, e11, e12, e13, e14, e15⟩
    simp only [Aeneas.Std.uncurry, spec_ok, Array.make_val]
    intro j hj
    interval_cases j
    · rw [show 10*0 = 8*0+0 by decide, offset _ (by decide)]
      exact e0
    · rw [show 10*1 = 8*0+10 by decide, offset _ (by decide)]
      exact e1
    · rw [show 10*2 = 8*0+20 by decide, offset _ (by decide)]
      exact e2
    · rw [show 10*3 = 8*0+30 by decide, offset _ (by decide)]
      exact e3
    · rw [show 10*4 = 8*0+40 by decide, offset _ (by decide)]
      exact e4
    · rw [show 10*5 = 8*0+50 by decide, offset _ (by decide)]
      exact e5
    · rw [show 10*6 = 8*0+60 by decide, offset _ (by decide)]
      exact e6
    · rw [show 10*7 = 8*0+70 by decide, offset _ (by decide)]
      exact e7
    · rw [show 10*8 = 8*10+0 by decide, offset _ (by decide)]
      exact e8
    · rw [show 10*9 = 8*10+10 by decide, offset _ (by decide)]
      exact e9
    · rw [show 10*10 = 8*10+20 by decide, offset _ (by decide)]
      exact e10
    · rw [show 10*11 = 8*10+30 by decide, offset _ (by decide)]
      exact e11
    · rw [show 10*12 = 8*10+40 by decide, offset _ (by decide)]
      exact e12
    · rw [show 10*13 = 8*10+50 by decide, offset _ (by decide)]
      exact e13
    · rw [show 10*14 = 8*10+60 by decide, offset _ (by decide)]
      exact e14
    · rw [show 10*15 = 8*10+70 by decide, offset _ (by decide)]
      exact e15
  change vector.portable.deserialize_10 s ⦃ _ ⦄
  simp only [vector.portable.deserialize_10,
    SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
  apply spec_mono raw
  intro r h j hj
  rw [h _ hj, laneEq _ (by decide) _ (bound _ _ _ _)]

theorem writeBlock10 : Write 10 ops.serialize_10 := by
  intro v f hv hf
  have len : v.elements.val.length = 16 := by scalar_tac
  have full : ∀ i < v.elements.val.length, v.elements.val[i]! = lane 10 (f i) := by
    intro i hi
    rw [len] at hi
    exact asLane 10 (by decide) _ (hf i hi) _ (hv i hi)
  have raw : vector.portable.serialize.serialize_10 v
      ⦃ r => ∀ j < 2*10, r.val[j]! = octet (bits 10 8 (8*j) f) ⦄ := by
    unfold vector.portable.serialize.serialize_10
    step as ⟨s0, hs0, _⟩
    rw [Array.val_to_slice] at hs0
    obtain ⟨len0, data0⟩ := subSlice (xs := v.elements.val) (fun j => lane 10 (f j)) 0 4 hs0 (by omega) full
    step with write10 s0 (fun j => f (0+j)) len0 data0 as
      ⟨a0,
       e0, e1, e2, e3, e4⟩
    step as ⟨s1, hs1, _⟩
    rw [Array.val_to_slice] at hs1
    obtain ⟨len1, data1⟩ := subSlice (xs := v.elements.val) (fun j => lane 10 (f j)) 4 4 hs1 (by omega) full
    step with write10 s1 (fun j => f (4+j)) len1 data1 as
      ⟨a1,
       e5, e6, e7, e8, e9⟩
    step as ⟨s2, hs2, _⟩
    rw [Array.val_to_slice] at hs2
    obtain ⟨len2, data2⟩ := subSlice (xs := v.elements.val) (fun j => lane 10 (f j)) 8 4 hs2 (by omega) full
    step with write10 s2 (fun j => f (8+j)) len2 data2 as
      ⟨a2,
       e10, e11, e12, e13, e14⟩
    step as ⟨s3, hs3, _⟩
    rw [Array.val_to_slice] at hs3
    obtain ⟨len3, data3⟩ := subSlice (xs := v.elements.val) (fun j => lane 10 (f j)) 12 4 hs3 (by omega) full
    step with write10 s3 (fun j => f (12+j)) len3 data3 as
      ⟨a3,
       e15, e16, e17, e18, e19⟩
    simp only [Aeneas.Std.uncurry, spec_ok, Array.make_val]
    intro j hj
    interval_cases j
    · rw [show 8*0 = 10*0+0 by decide, offset _ (by decide)]
      exact e0
    · rw [show 8*1 = 10*0+8 by decide, offset _ (by decide)]
      exact e1
    · rw [show 8*2 = 10*0+16 by decide, offset _ (by decide)]
      exact e2
    · rw [show 8*3 = 10*0+24 by decide, offset _ (by decide)]
      exact e3
    · rw [show 8*4 = 10*0+32 by decide, offset _ (by decide)]
      exact e4
    · rw [show 8*5 = 10*4+0 by decide, offset _ (by decide)]
      exact e5
    · rw [show 8*6 = 10*4+8 by decide, offset _ (by decide)]
      exact e6
    · rw [show 8*7 = 10*4+16 by decide, offset _ (by decide)]
      exact e7
    · rw [show 8*8 = 10*4+24 by decide, offset _ (by decide)]
      exact e8
    · rw [show 8*9 = 10*4+32 by decide, offset _ (by decide)]
      exact e9
    · rw [show 8*10 = 10*8+0 by decide, offset _ (by decide)]
      exact e10
    · rw [show 8*11 = 10*8+8 by decide, offset _ (by decide)]
      exact e11
    · rw [show 8*12 = 10*8+16 by decide, offset _ (by decide)]
      exact e12
    · rw [show 8*13 = 10*8+24 by decide, offset _ (by decide)]
      exact e13
    · rw [show 8*14 = 10*8+32 by decide, offset _ (by decide)]
      exact e14
    · rw [show 8*15 = 10*12+0 by decide, offset _ (by decide)]
      exact e15
    · rw [show 8*16 = 10*12+8 by decide, offset _ (by decide)]
      exact e16
    · rw [show 8*17 = 10*12+16 by decide, offset _ (by decide)]
      exact e17
    · rw [show 8*18 = 10*12+24 by decide, offset _ (by decide)]
      exact e18
    · rw [show 8*19 = 10*12+32 by decide, offset _ (by decide)]
      exact e19
  obtain ⟨r,eq,hr⟩ := spec_imp_exists raw
  have out : ops.serialize_10 v = .ok r := by
    change vector.portable.serialize_10 v = _
    rw [vector.portable.serialize_10, eq, bind_ok]
    rfl
  rw [out,spec_ok]
  exact hr

theorem readBlock11 : Read 11 ops.deserialize_11 := by
  intro s f hs full
  have raw : vector.portable.serialize.deserialize_11 s
      ⦃ r => ∀ j < 16, r.elements.val[j]! = lane 11 (bits 8 11 (11*j) f) ⦄ := by
    unfold vector.portable.serialize.deserialize_11
    step as ⟨s0, hs0, _⟩
    obtain ⟨len0, data0⟩ := subSlice (xs := s.val) (fun j => octet (f j)) 0 11 hs0 (by omega) full
    step with read11 s0 (fun j => f (0+j)) len0 data0 as
      ⟨a0,
       e0, e1, e2, e3, e4, e5, e6, e7⟩
    step as ⟨s1, hs1, _⟩
    obtain ⟨len1, data1⟩ := subSlice (xs := s.val) (fun j => octet (f j)) 11 11 hs1 (by omega) full
    step with read11 s1 (fun j => f (11+j)) len1 data1 as
      ⟨a1,
       e8, e9, e10, e11, e12, e13, e14, e15⟩
    simp only [Aeneas.Std.uncurry, spec_ok, Array.make_val]
    intro j hj
    interval_cases j
    · rw [show 11*0 = 8*0+0 by decide, offset _ (by decide)]
      exact e0
    · rw [show 11*1 = 8*0+11 by decide, offset _ (by decide)]
      exact e1
    · rw [show 11*2 = 8*0+22 by decide, offset _ (by decide)]
      exact e2
    · rw [show 11*3 = 8*0+33 by decide, offset _ (by decide)]
      exact e3
    · rw [show 11*4 = 8*0+44 by decide, offset _ (by decide)]
      exact e4
    · rw [show 11*5 = 8*0+55 by decide, offset _ (by decide)]
      exact e5
    · rw [show 11*6 = 8*0+66 by decide, offset _ (by decide)]
      exact e6
    · rw [show 11*7 = 8*0+77 by decide, offset _ (by decide)]
      exact e7
    · rw [show 11*8 = 8*11+0 by decide, offset _ (by decide)]
      exact e8
    · rw [show 11*9 = 8*11+11 by decide, offset _ (by decide)]
      exact e9
    · rw [show 11*10 = 8*11+22 by decide, offset _ (by decide)]
      exact e10
    · rw [show 11*11 = 8*11+33 by decide, offset _ (by decide)]
      exact e11
    · rw [show 11*12 = 8*11+44 by decide, offset _ (by decide)]
      exact e12
    · rw [show 11*13 = 8*11+55 by decide, offset _ (by decide)]
      exact e13
    · rw [show 11*14 = 8*11+66 by decide, offset _ (by decide)]
      exact e14
    · rw [show 11*15 = 8*11+77 by decide, offset _ (by decide)]
      exact e15
  change vector.portable.deserialize_11 s ⦃ _ ⦄
  simp only [vector.portable.deserialize_11,
    SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
  apply spec_mono raw
  intro r h j hj
  rw [h _ hj, laneEq _ (by decide) _ (bound _ _ _ _)]

theorem writeBlock11 : Write 11 ops.serialize_11 := by
  intro v f hv hf
  have len : v.elements.val.length = 16 := by scalar_tac
  have full : ∀ i < v.elements.val.length, v.elements.val[i]! = lane 11 (f i) := by
    intro i hi
    rw [len] at hi
    exact asLane 11 (by decide) _ (hf i hi) _ (hv i hi)
  have raw : vector.portable.serialize.serialize_11 v
      ⦃ r => ∀ j < 2*11, r.val[j]! = octet (bits 11 8 (8*j) f) ⦄ := by
    unfold vector.portable.serialize.serialize_11
    step as ⟨s0, hs0, _⟩
    rw [Array.val_to_slice] at hs0
    obtain ⟨len0, data0⟩ := subSlice (xs := v.elements.val) (fun j => lane 11 (f j)) 0 8 hs0 (by omega) full
    step with write11 s0 (fun j => f (0+j)) len0 data0 as
      ⟨a0,
       e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩
    step as ⟨s1, hs1, _⟩
    rw [Array.val_to_slice] at hs1
    obtain ⟨len1, data1⟩ := subSlice (xs := v.elements.val) (fun j => lane 11 (f j)) 8 8 hs1 (by omega) full
    step with write11 s1 (fun j => f (8+j)) len1 data1 as
      ⟨a1,
       e11, e12, e13, e14, e15, e16, e17, e18, e19, e20, e21⟩
    simp only [Aeneas.Std.uncurry, spec_ok, Array.make_val]
    intro j hj
    interval_cases j
    · rw [show 8*0 = 11*0+0 by decide, offset _ (by decide)]
      exact e0
    · rw [show 8*1 = 11*0+8 by decide, offset _ (by decide)]
      exact e1
    · rw [show 8*2 = 11*0+16 by decide, offset _ (by decide)]
      exact e2
    · rw [show 8*3 = 11*0+24 by decide, offset _ (by decide)]
      exact e3
    · rw [show 8*4 = 11*0+32 by decide, offset _ (by decide)]
      exact e4
    · rw [show 8*5 = 11*0+40 by decide, offset _ (by decide)]
      exact e5
    · rw [show 8*6 = 11*0+48 by decide, offset _ (by decide)]
      exact e6
    · rw [show 8*7 = 11*0+56 by decide, offset _ (by decide)]
      exact e7
    · rw [show 8*8 = 11*0+64 by decide, offset _ (by decide)]
      exact e8
    · rw [show 8*9 = 11*0+72 by decide, offset _ (by decide)]
      exact e9
    · rw [show 8*10 = 11*0+80 by decide, offset _ (by decide)]
      exact e10
    · rw [show 8*11 = 11*8+0 by decide, offset _ (by decide)]
      exact e11
    · rw [show 8*12 = 11*8+8 by decide, offset _ (by decide)]
      exact e12
    · rw [show 8*13 = 11*8+16 by decide, offset _ (by decide)]
      exact e13
    · rw [show 8*14 = 11*8+24 by decide, offset _ (by decide)]
      exact e14
    · rw [show 8*15 = 11*8+32 by decide, offset _ (by decide)]
      exact e15
    · rw [show 8*16 = 11*8+40 by decide, offset _ (by decide)]
      exact e16
    · rw [show 8*17 = 11*8+48 by decide, offset _ (by decide)]
      exact e17
    · rw [show 8*18 = 11*8+56 by decide, offset _ (by decide)]
      exact e18
    · rw [show 8*19 = 11*8+64 by decide, offset _ (by decide)]
      exact e19
    · rw [show 8*20 = 11*8+72 by decide, offset _ (by decide)]
      exact e20
    · rw [show 8*21 = 11*8+80 by decide, offset _ (by decide)]
      exact e21
  obtain ⟨r,eq,hr⟩ := spec_imp_exists raw
  have out : ops.serialize_11 v = .ok r := by
    change vector.portable.serialize_11 v = _
    rw [vector.portable.serialize_11, eq, bind_ok]
    rfl
  rw [out,spec_ok]
  exact hr

end MLKEM.Equivalence.Libcrux.Layout
