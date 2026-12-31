import MLKEM.Equivalence.Libcrux.Noise.NoisePRF

/-! The extracted sampling loop processes independent polynomials. Its
two arithmetic obligations concern one CBD sample and one forward NTT. -/

namespace MLKEM.Equivalence.Libcrux.Noise
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable KeyGeneration Matrix

abbrev PolyRel := Poly → RE → Prop

variable [p : Params]

def VecRep (R : PolyRel) : KeyGeneration.Relation :=
  fun xs a => ∀ j : Fin K.val, R (xs[j.val]'(by rw [← rankEq]; exact j.isLt)) (atIdx a j)

def CBD (B : PolyRel) : Prop :=
  ∀ (bytes : Bytes (64*eta1)) (s : Slice U8), s.val = bytes.toList.map byte →
    ∃ x, sampling.sample_from_binomial_distribution (config p).eta ops s = .ok x ∧
      B (samplePolyCBD eta1 bytes) x

def Forward (B R : PolyRel) : Prop :=
  ∀ f a, B f a → ∃ x, ntt.ntt_binomially_sampled_ring_element ops a = .ok x ∧ R (Models.Gaudi.ntt f) x

variable [Keccak] {B R : PolyRel}

theorem sampleLoop (cbd : CBD B) (forward : Forward B R)
    (sigma : Seed) (start : Nat) (src : Batch K (config p).randomSize)
    (hs : ∀ j, BytesFor eta1 sigma (start+j.val) (atIdx src j)) :
    ind_cpa.sample_vector_cbd_then_ntt_loop (config p).eta ops ⟨0#usize, K⟩ emptyRings src
      ⦃ r => VecRep R (nttv (noiseVec eta1 sigma start)) r ⦄ := by
  let inv := fun n (v : KeyGeneration.Rings) => ∀ j : Fin K.val, j.val < n →
    R (Models.Gaudi.ntt (noise eta1 sigma (start+j.val))) (atIdx v j)
  unfold ind_cpa.sample_vector_cbd_then_ntt_loop
  apply forRange K _ inv _ _ (by intro j hj; omega)
  · rintro r y _ _ hn hy
    simp only [ind_cpa.sample_vector_cbd_then_ntt_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    intro j
    simpa [nttv, noiseVec] using hy j j.isLt
  · intro r r' y lt _ hn hy
    simp only [ind_cpa.sample_vector_cbd_then_ntt_loop.body, hn, bind_ok]
    step as ⟨a, ha⟩
    let j : Fin K.val := ⟨r.start.val, lt⟩
    change a = atIdx src j at ha
    obtain ⟨x, eq, bx⟩ := cbd (prf eta1 sigma (start+j.val)) a.to_slice (by rw [ha, Array.val_to_slice]; exact hs j)
    obtain ⟨z, ret, hz⟩ := forward _ _ bx
    simp only [lift, bind_ok, eq]
    step as ⟨v, hv⟩
    step as ⟨b, back, hb, hback⟩
    change b = atIdx v j at hb
    simp only [hv, atSet, j, if_true] at hb
    simp only [hb, ret, bind_ok, spec_ok, hback, hv]
    refine ⟨_, rfl, ?_⟩
    intro i hi
    simp only [atSet]
    split
    · have e : i = j := Fin.ext (by assumption)
      subst i
      exact hz
    · exact hy i (by omega)

omit p [Keccak] in
theorem wipeBatch {k n : Usize} (a : Batch k n) :
    ∃ b, Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
      (Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize n
        Models.Libcrux.U8.Insts.Libcrux_secretsZeroizationZeroize) a = .ok b := by
  apply wipeArray
  intro x
  obtain ⟨y, eq, _⟩ := spec_imp_exists (wipe x)
  exact ⟨y, eq⟩

omit p [Keccak] in
theorem clone (a : PrfSeed) : core.array.CloneArray.clone core.clone.CloneU8 a = .ok a := by
  have sp : core.array.CloneArray.clone core.clone.CloneU8 a ⦃ r => r = a ⦄ := by
    step as ⟨r, h⟩
    exact h.symm
  obtain ⟨_, eq, rfl⟩ := spec_imp_exists sp
  exact eq

theorem vector (cbd : CBD B) (forward : Forward B R) : NoiseSpec (VecRep R) := by
  intro h sigma start valid
  have le : start + K.val < 256 := by
    have := rank
    rw [rankEq]
    omega
  have len : (config p).randomSize.val = 64*eta1 := by
    rcases p with ⟨_ | _ | _⟩ <;> rfl
  obtain ⟨src, dst, inc, prfs, bytes⟩ := prepare h configValid eta1 len sigma start le
  obtain ⟨x, eq, hx⟩ := spec_imp_exists (sampleLoop cbd forward sigma start dst bytes)
  obtain ⟨_, hs⟩ := wipeBatch src
  obtain ⟨_, hd⟩ := wipeBatch dst
  refine ⟨x, ?_, hx⟩
  unfold ind_cpa.sample_vector_cbd_then_ntt
  rw [clone, bind_ok]
  dsimp only
  rw [inc, bind_ok, uncurry_apply_pair]
  change hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.PRFxN
    (config p).randomSize src = .ok dst at prfs
  rw [prfs]
  simp only [eq, bind_ok, hs, hd, rankEq]

theorem keygen {T : KeyGeneration.Relation} (cbd : CBD B) (forward : Forward B R)
    (mul : ComputeSpec (VecRep R) T) (ser : SerializeSpec (VecRep R) T) : Keygen :=
  KeyGeneration.keygen (vector cbd forward) mul ser

end MLKEM.Equivalence.Libcrux.Noise
