import MLKEM.Equivalence.Libcrux.Matrix.MatrixLoop

/-! Copy the first 256 coefficients into a portable ring element.
Each of its 16 vectors contains 16 consecutive canonical representatives. -/

namespace MLKEM.Equivalence.Libcrux.Matrix
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

open Models.Libcrux.vector.portable
variable {k : Usize}

theorem fromSlice (s : Slice I16) (h : s.val.length = 16) :
    ops.from_i16_array s ⦃ r => r.elements.val = s.val ⦄ := by
  change vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.from_i16_array s ⦃ r => r.elements.val = s.val ⦄
  simp only [vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations.from_i16_array,
    SharedASlice.Insts.Libcrux_secretsTraitsClassifyRefSharedASlice.classify_ref, bind_ok]
  unfold vector_type.from_i16_array
  step as ⟨t, ht, len⟩
  step as ⟨r, hr⟩
  cases r with
  | Err err => cases err; exact False.elim (hr len)
  | Ok a =>
    simp only [core.result.Result.unwrap, bind_ok, spec_ok]
    simpa [ht, List.slice, List.take_of_length_le (le_of_eq h)] using hr.1

def Row (p : Poly) (i : Nat) := Lanes fun j x => x.val = ↑(p.getD (i*16+j) 0).val

def Rep (p : Poly) (x : RE) := Filled (Row p) 16 x.coefficients.val

def IntegerRow (f : Nat → Int) (i : Nat) := Lanes fun j x => x.val = f (i*16+j)

theorem packIntegers (f : Nat → Int) (a : Slice I16) (len : a.val.length = 256)
    (read : ∀ j < 256, a.val[j]!.val = f j) :
    polynomial.from_i16_array ops a ⦃ r => Filled (IntegerRow f) 16 r.coefficients.val ⦄ := by
  unfold polynomial.from_i16_array polynomial.from_i16_array_loop
  have hz : polynomial.ZERO ops = .ok zeroRE := zero
  rw [hz, bind_ok]
  unfold polynomial.VECTORS_IN_RING_ELEMENT
  apply forRange 16#usize _ (fun n (x : RE) => Filled (IntegerRow f) n x.coefficients.val)
    _ _ (by intro j hj; omega)
  · rintro r y _ _ hn h
    simp only [polynomial.from_i16_array_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h⟩
  · intro r r' y lt _ hn h
    simp only [polynomial.from_i16_array_loop.body, hn, bind_ok, uncurry_apply_pair]
    change r.start.val < 16 at lt
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step as ⟨s, hs, ls⟩
    step with fromSlice s (by scalar_tac) as ⟨t, ht⟩
    step as ⟨v, hv⟩
    subst v
    refine ⟨_, rfl, ?_⟩
    rw [Array.set_val_eq]
    apply fill h rfl
    intro l hl
    rw [ht, sliceGet hs (by scalar_tac) l (by scalar_tac), read _ (by scalar_tac)]
    simp [hi]

theorem pack (p : Poly) (a : Slice I16) (ha : a.val.map IScalar.val = values p.toList) :
    polynomial.from_i16_array ops a ⦃ r => Rep p r ⦄ := by
  have len : a.val.length = 256 := by simpa [values] using congrArg List.length ha
  have read (j : Nat) (hj : j < 256) : a.val[j]!.val = ↑(p.getD j 0).val := by
    have e := congrArg (fun l : List Int => l[j]!) ha
    simp [values, getElem!_pos, len, hj, Vector.getD] at e ⊢
    exact e
  exact packIntegers (fun j => ↑(p.getD j 0).val) a len read

open KeyGeneration (hasher)

noncomputable abbrev convert (k : Usize) :=
  sampling.sample_from_xof.closure.Insts.CoreOpsFunctionFnMutTupleArrayI16272PolynomialRingElement
    ops (hasher k)

theorem onePoly (p : Poly) (a : Slots) (h : FlatOk p a) :
    (convert k).call_mut () a ⦃ r => Rep p r.1 ⦄ := by
  change sampling.sample_from_xof.closure.Insts.CoreOpsFunctionFnMutTupleArrayI16272PolynomialRingElement.call_mut
    ops (hasher k) () a ⦃ r => Rep p r.1 ⦄
  unfold sampling.sample_from_xof.closure.Insts.CoreOpsFunctionFnMutTupleArrayI16272PolynomialRingElement.call_mut
  step as ⟨s, hs⟩
  have ha : s.val.map IScalar.val = values p.toList := by
    simpa [hs, List.slice, FlatOk] using h
  unfold polynomial.PolynomialRingElement.from_i16_array
  step with pack p s ha as ⟨x, hx⟩
  exact hx

theorem convertList (k : Usize) (xs : List Slots) (f : Fin xs.length → Option Poly)
    (h : ∀ i, ∃ p, f i = some p ∧ FlatOk p xs[i.val]) :
    ∃ ys, Externals.mapMut (convert k) () xs = .ok ys ∧ ∃ he : ys.length = xs.length,
      ∀ i, ∃ p, f i = some p ∧ Rep p (ys[i.val]'(he.symm ▸ i.isLt)) := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl, fun i => Fin.elim0 i⟩
  | cons x xs ih =>
    obtain ⟨p, hp, hx⟩ := h ⟨0, by simp⟩
    obtain ⟨⟨y, _⟩, eq, hy⟩ := spec_imp_exists (onePoly (k := k) p x hx)
    obtain ⟨ys, ret, len, ok⟩ := ih (fun i => f i.succ) (fun i => h i.succ)
    refine ⟨y :: ys, ?_, by simp [len], ?_⟩
    · rw [Externals.mapMut, eq, bind_ok]
      change (Externals.mapMut (convert k) () xs >>= fun zs => Result.ok (y :: zs)) = _
      rw [ret, bind_tc_ok]
    · rintro ⟨_|i, hi⟩
      · exact ⟨_, hp, hy⟩
      · exact ok ⟨i, by simpa using hi⟩

theorem convertAll (xs : Buffers k) (f : Fin k.val → Option Poly) (h : Outputs f FlatOk xs) :
    ∃ ys, core.array.Array.map (convert k) xs () = .ok ys ∧ Outputs f Rep ys := by
  obtain ⟨ys, eq, len, ok⟩ := convertList k xs.val (fun i => f (i.cast xs.property))
    (fun i => h (i.cast xs.property))
  refine ⟨.from ys (len.trans xs.property), ?_, ?_⟩
  simp only [core.array.Array.map, Externals.arrayMap, eq, bind_ok, Externals.intoArray,
    dif_pos (len.trans xs.property)]
  intro i
  simp only [atIdx, Array.from_val]
  exact ok (i.cast xs.property.symm)

theorem sampleXof [Keccak] (hashes : Shake128Agreement) (hk : Valid k)
    (seeds : Batch k 34#usize) (s : States k)
    (hs : ∀ i, s i = Keccak.shake128Absorb (readBytes (atIdx seeds i).to_slice)) :
    Sim (answer (startFeed s)) Rep (sampling.sample_from_xof ops (hasher k) seeds) := by
  obtain ⟨rel, state, rand, st, link, hinit, first, ready⟩ := initialBatch hashes hk seeds s hs
  obtain ⟨d, c, v, eq, ok⟩ := startBatch hk link s rand st ready
  unfold sampling.sample_from_xof
  rw [hinit, bind_ok, first, bind_ok]
  change Sim _ Rep (sampling.sample_from_uniform_distribution_next ops rand
    (Array.repeat k 0#usize) (initBuffers k) >>= fun u =>
    sampling.sample_from_xof_loop ops (hasher k) u.2.1 u.2.2 st u.1 >>= fun a =>
      core.array.Array.map (convert k) a ())
  rw [eq, bind_tc_ok]
  dsimp only
  rcases ok with ⟨div, hn⟩ | ⟨a, ret, hout⟩
  · exact Or.inl ⟨by rw [div, bind_tc_div], hn⟩
  · rw [ret, bind_tc_ok]
    exact Or.inr (convertAll a _ hout)

end MLKEM.Equivalence.Libcrux.Matrix
