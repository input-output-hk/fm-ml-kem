import MLKEM.Equivalence.Libcrux.Matrix.MatrixScan

/-! The portable rejection sampler consumes 24 bytes at a time.
Only the prefix up to the accepted count is meaningful. -/

namespace MLKEM.Equivalence.Libcrux.Matrix
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

open Models.Libcrux.vector.portable.sampling

def Stores (xs : List Coeff) (s : Slice I16) (n : Usize) :=
  s.val.length = 16 ∧ n.val = xs.length ∧ (s.val.take n.val).map IScalar.val = values xs

theorem storeOk {xs : List Coeff} {s : Slice I16} {n m : Usize} (h : Stores xs s n)
    (lt : n.val < 16) (hm : m.val = n.val+1)
    {d : Nat} {x : I16} (hd : d < q) (hx : x.val = ↑d) :
    Stores (xs ++ one d) (s.set n x) m := by
  obtain ⟨hl, hn, hv⟩ := h
  refine ⟨by rw [Slice.set_val_eq, List.length_set, hl], ?_, ?_⟩
  · simp [one, hd, hm, hn]
  · rw [hm]
    exact appendOne _ _ _ _ _ hv hl lt hd hx

theorem first (xs : List Coeff) (s : Slice I16) (n : Usize) (r : Range)
    (h : Stores xs s n) (lt : n.val ≤ 14) (x : I16) (d : Nat) (hx : x.val = ↑d) :
    (do
      if x < vector.traits.FIELD_MODULUS then
        let (s', m) ← if n < 16#usize then do
          let t ← Slice.update s n x
          let j ← n + 1#usize
          Result.ok (t, j)
        else Result.ok (s, n)
        Result.ok (s', m, r)
      else Result.ok (s, n, r)) ⦃ z => z.2.2 = r ∧ Stores (xs ++ one d) z.1 z.2.1 ∧ z.2.1.val < 16 ⦄ := by
  have cmp : x < vector.traits.FIELD_MODULUS ↔ d < q := by
    unfold vector.traits.FIELD_MODULUS q
    scalar_tac
  have hl := h.1
  split
  · rw [if_pos (show n < 16#usize by scalar_tac)]
    step as ⟨t, ht⟩
    step as ⟨j, hj⟩
    subst t
    exact ⟨storeOk h (by omega) hj (cmp.mp (by assumption)) hx, by omega⟩
  · rw [spec_ok]
    have hd : ¬d < q := by exact mt cmp.mpr (by assumption)
    exact ⟨rfl, by simpa [one, hd] using h, by simpa using (show n.val < 16 by omega)⟩

theorem reject (b : List UInt8) (a : Slice U8) (ha : a.val = b.map byte) (hl : b.length = 24)
    (s : Slice I16) (hs : s.val.length = 16) :
    ops.rej_sample a s ⦃ r => Stores (scan b 8) r.2 r.1 ⦄ := by
  change rej_sample a s ⦃ r => Stores (scan b 8) r.2 r.1 ⦄
  have al : a.val.length = 24 := by simp [ha, hl]
  unfold rej_sample
  step as ⟨endIdx, he⟩
  have len : endIdx.val = 8 := by rw [he, Slice.len_val]; exact congrArg (· / 3) al
  unfold rej_sample_loop
  apply forRange endIdx _ (fun i (p : Slice I16 × Usize) => Stores (scan b i) p.1 p.2)
    _ _ (by simp [Stores, hs, scan, values])
  · rintro r ⟨t, n⟩ _ _ hn h
    simp only [rej_sample_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [len] at h; exact h⟩
  · rintro r r' ⟨t, n⟩ lt _ hn h
    simp only [rej_sample_loop.body, hn, bind_ok, uncurry_apply_pair]
    step*
    have get (i : Nat) (hi : i < a.val.length) : a.val[i] = byte b[i]! := by
      rw [← getElem!_pos a.val i hi, ha, getElem!_pos _ i (by simp; omega),
        List.getElem_map, getElem!_pos b i (by omega)]
    have bits : d1.val = ↑(lo b[3*r.start.val]! b[3*r.start.val+1]!) ∧
        d2.val = ↑(hi b[3*r.start.val+1]! b[3*r.start.val+2]!) := by
      simp only [IScalar.val, d1_post1, d2_post1, i9_post1, i8_post1, i10_post1, i11_post1,
        b1_post, b2_post, b3_post, i3_post, i5_post, i7_post, get, i2_post, i4_post, i6_post,
        i1_post, Nat.mul_comm r.start.val 3, Nat.add_zero]
      exact decodeBits _ _ _
    have lt' : n.val ≤ 14 := by
      have hh : n.val = (scan b r.start.val).length := h.2.1
      have := bound b r.start.val
      omega
    obtain ⟨⟨u, m, w⟩, eq, hw, hu, hm⟩ := spec_imp_exists (first _ t n r' h lt' d1 _ bits.1)
    change w = r' at hw
    subst w
    rw [eq, bind_ok]
    have cmp : d2 < vector.traits.FIELD_MODULUS ↔
        hi b[3*r.start.val+1]! b[3*r.start.val+2]! < q := by
      have := bits.2
      unfold vector.traits.FIELD_MODULUS q
      scalar_tac
    dsimp only at hm hu
    have hl' := hu.1
    change (if d2 < vector.traits.FIELD_MODULUS then
        if m < 16#usize then do
          let v ← Slice.update u m d2
          let l ← m + 1#usize
          Result.ok (ControlFlow.cont (r', v, l))
        else Result.ok (.cont (r', u, m))
      else Result.ok (.cont (r', u, m)) : Result (ControlFlow (Range × Slice I16 × Usize)
        (Usize × Slice I16))) ⦃ z => ∃ a : Slice I16 × Usize, z = .cont (r', a) ∧
          Stores (scan b (r.start.val+1)) a.1 a.2 ⦄
    split
    · rw [if_pos (show m < 16#usize by scalar_tac)]
      step as ⟨v, hv⟩
      step as ⟨l, hl''⟩
      subst v
      exact ⟨_, rfl, storeOk hu hm hl'' (cmp.mp (by assumption)) bits.2⟩
    · rw [spec_ok]
      have hd := mt cmp.mpr (by assumption)
      exact ⟨_, rfl, by simpa only [scan.eq_2, one, if_neg hd, List.append_nil] using hu⟩

end MLKEM.Equivalence.Libcrux.Matrix
