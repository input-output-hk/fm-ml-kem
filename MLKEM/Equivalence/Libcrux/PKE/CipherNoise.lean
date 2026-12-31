import MLKEM.Equivalence.Libcrux.PKE.CipherMatrix

/-! Encryption samples the error vector using the second batch of
nonces and one last polynomial with a separate SHAKE256 call. -/

namespace MLKEM.Equivalence.Libcrux.Cipher
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Matrix (K rankEq atIdx Mat)
open Product (Vec)
open KeyGeneration Noise Matrix
variable [p : Params] [Keccak]

omit p [Keccak] in
theorem sample2 (xs : Bytes (64*2)) (s : Slice U8) (hs : s.val = xs.toList.map byte) :
    sampling.sample_from_binomial_distribution 2#usize ops s
      ⦃ r => Binomial.Centered 2 (samplePolyCBD 2 xs) r ⦄ := by
  have e : UScalar.cast .U32 2#usize = 2#u32 := by scalar_tac
  simp only [sampling.sample_from_binomial_distribution, lift, bind_ok, e]
  exact Binomial.sample2Spec xs s hs

theorem errorLoop (sigma : Seed) (src : Batch K 128#usize)
    (hs : ∀ j, BytesFor 2 sigma (kvec+j.val) (atIdx src j)) :
    ind_cpa.sample_ring_element_cbd_loop 2#usize ops ⟨0#usize, K⟩ emptyRings src
      ⦃ r => VecRep (Binomial.Centered 2) (noiseVec eta2 sigma kvec) r ⦄ := by
  let inv := fun n (v : Vec) => ∀ j : Fin K.val, j.val < n →
    Binomial.Centered 2 (noise 2 sigma (kvec+j.val)) (atIdx v j)
  unfold ind_cpa.sample_ring_element_cbd_loop
  apply forRange K _ inv _ _ (by intro j hj; omega)
  · rintro r y _ _ hn hy
    simp only [ind_cpa.sample_ring_element_cbd_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    intro j
    simpa [eta2, noiseVec] using hy j j.isLt
  · intro r r' y lt _ hn hy
    simp only [ind_cpa.sample_ring_element_cbd_loop.body, hn, bind_ok]
    step as ⟨a, ha⟩
    let j : Fin K.val := ⟨r.start.val, lt⟩
    change a = atIdx src j at ha
    obtain ⟨x, eq, bx⟩ := spec_imp_exists
      (sample2 (prf 2 sigma (kvec+j.val)) a.to_slice (by rw [ha, Array.val_to_slice]; exact hs j))
    simp only [lift, bind_ok, eq]
    step as ⟨v, hv⟩
    subst v
    refine ⟨_,rfl,?_⟩
    intro i hi
    rw [atSet]
    split
    · have e : i = j := Fin.ext (by assumption)
      subst i
      exact bx
    · exact hy i (by omega)

theorem errors (h : HashAgreement) (sigma : Seed) :
    ∃ x, ind_cpa.sample_ring_element_cbd 128#usize 2#usize ops (hasher K) (prfInput sigma)
      (byte kvec.toUInt8) emptyRings = .ok (byte (2*kvec).toUInt8,x) ∧
        VecRep (Binomial.Centered 2) (noiseVec eta2 sigma kvec) x := by
  have le : kvec + K.val < 256 := by
    have := rank
    rw [rankEq]
    omega
  obtain ⟨src, dst, inc, prfs, bytes⟩ := prepare (size := 128#usize) h configValid 2 rfl sigma kvec le
  obtain ⟨x, eq, hx⟩ := spec_imp_exists (errorLoop sigma dst bytes)
  obtain ⟨_, hs⟩ := wipeBatch src
  obtain ⟨_, hd⟩ := wipeBatch dst
  refine ⟨x, ?_, hx⟩
  unfold ind_cpa.sample_ring_element_cbd
  rw [Noise.clone, bind_ok]
  dsimp only
  rw [inc, bind_ok]
  rw [uncurry_apply_pair]
  change hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.PRFxN
    128#usize src = .ok dst at prfs
  rw [prfs]
  simp only [eq, bind_ok, hs, hd, rankEq, two_mul]

theorem lastError (h : HashAgreement) (sigma : Seed) :
    ∃ (a : PrfSeed) (b : Buffer 128#usize) (x : RE), Array.update (prfInput sigma) 32#usize (byte (2*kvec).toUInt8) = .ok a ∧
      (hasher K).PRF 128#usize a.to_slice = .ok b ∧
      sampling.sample_from_binomial_distribution 2#usize ops b.to_slice = .ok x ∧
      Binomial.Centered 2 (noise eta2 sigma (2*kvec)) x := by
  let a := (prfInput sigma).set 32#usize (byte (2*kvec).toUInt8)
  have read : readBytes a.to_slice = sigma.toList ++ [(2*kvec).toUInt8] := by
    unfold readBytes
    rw [Array.val_to_slice]
    have eq : a.val = (sigma.toList ++ [(2*kvec).toUInt8]).map byte := by
      simp [a, Array.set_val_eq, prfInput, List.set_append_right]
    rw [eq, List.map_map]
    exact List.map_id _
  have pr : hash_functions.portable.PRF 128#usize a.to_slice
      ⦃ r => BytesFor 2 sigma (2*kvec) r ⦄ := by
    unfold hash_functions.portable.PRF
    step as ⟨s,back,hs,hb⟩
    obtain ⟨out, eq, bytes⟩ := h.shake s a.to_slice
    have dst : s.val.length = 64*2 := by rw [hs, Array.repeat_val, List.length_replicate]; rfl
    rw [read, dst] at bytes
    have sizeEq : out.val.length = (128#usize).val := by rw [bytes, List.length_map, Vector.length_toList]; rfl
    simp only [eq, bind_ok, spec_ok, hb]
    simpa only [BytesFor, Array.from_slice, dite_eq_left sizeEq, Array.from_val, prf] using bytes
  obtain ⟨b,eq,bytes⟩ := spec_imp_exists pr
  obtain ⟨x,ret,hx⟩ := spec_imp_exists (sample2 (prf 2 sigma (2*kvec)) b.to_slice (by rw [Array.val_to_slice]; exact bytes))
  exact ⟨a,b,x,Matrix.updateAt _ _ (by decide) _,eq,ret,hx⟩

end MLKEM.Equivalence.Libcrux.Cipher
