import Zswap.Equivalence.Libcrux.Noise.BinomialChunk

/-! Complete refinement of the portable centered binomial samplers.
Each lane stores an integer in the centered range representing its
coefficient in ZMod 3329. -/

namespace Zswap.Equivalence.Libcrux.Binomial
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

def Centered (eta : Nat) (f : Poly) (x : RE) : Prop :=
  Filled (fun i => Lanes (fun j a => -(eta : Int) ≤ a.val ∧ a.val ≤ (eta : Int) ∧
    (a.val : Coeff) = f.getD (i*16+j) 0)) 16 x.coefficients.val

variable {eta : Nat}

theorem store (xs : Bytes (64*eta)) (a : Data) (ha : Prefix (delta xs eta) 256 a) :
    polynomial.PolynomialRingElement.from_i16_array ops a.to_slice
      ⦃ r => Centered eta (samplePolyCBD eta xs) r ⦄ := by
  have read (j : Nat) (hj : j < 256) : a.to_slice.val[j]!.val = delta xs eta j := by
    have le : j < a.val.length := by scalar_tac
    change a.val[j]!.val = _
    rw [getElem!_pos a.val j le]
    exact ha j hj le
  apply spec_mono (Matrix.packIntegers (delta xs eta) a.to_slice (by scalar_tac) read)
  intro x h i hi hi' j hj
  have eq := h i hi hi' j hj
  dsimp only at eq ⊢
  rw [eq, Packing.getD _ _ (by omega), coeff xs _ (by omega)]
  exact ⟨(deltaBound _ _ _).1, (deltaBound _ _ _).2, rfl⟩

theorem clear (a : Data) :
    Models.Libcrux.Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize
      Models.Libcrux.I16.Insts.Libcrux_secretsZeroizationZeroize a ⦃ _ => True ⦄ := by
  obtain ⟨_, eq⟩ := KeyGeneration.wipeArray Models.Libcrux.I16.Insts.Libcrux_secretsZeroizationZeroize
    (fun _ => ⟨0#i16, rfl⟩) a
  rw [eq, spec_ok]
  trivial

theorem reads (xs : Bytes (64*eta)) (s : Slice U8) (hs : s.val = xs.toList.map byte) :
    ChunkReads (src xs) 0 s := by
  intro i hi
  have hi' : i < 64*eta := by simpa [hs] using hi
  rw [hs, getElem!_pos (xs.toList.map byte) i (by simpa using hi'), List.getElem_map,
    Vector.getElem_toList, Nat.zero_add, src, Packing.getD _ _ hi']
  rfl

theorem loop2 (xs : Bytes (64*2)) (s : Slice U8) (hs : s.val = xs.toList.map byte)
    (u : Chunks) (hu : remaining s 4#usize (by scalar_tac) 0 u) :
    sampling.sample_from_binomial_distribution_2_loop0 ⟨u, 0#usize⟩ (Array.repeat 256#usize 0#i16)
      ⦃ a => Prefix (delta xs 2) 256 a ⦄ := by
  have eq : (fun (t, a) => sampling.sample_from_binomial_distribution_2_loop0.body t a) =
      each chunksIt process2 := by
    funext ⟨t, a⟩
    unfold sampling.sample_from_binomial_distribution_2_loop0.body each
    dsimp only
    congr 1
    funext ⟨o, r⟩
    rcases o with _ | ⟨j, b⟩ <;> rfl
  unfold sampling.sample_from_binomial_distribution_2_loop0
  rw [eq]
  refine chunksBy (src xs) 0 32 (by decide) s 4#usize (by scalar_tac) (by simp [hs])
    (reads xs s hs) u hu (fun i => Prefix (delta xs 2) (8*i)) _
    (by intro j hj; omega) process2 ?_
  intro k b r a hk len hr ha
  rw [Nat.zero_add] at hr
  exact process2_spec xs k b r a hk len hr ha

theorem sample2Spec (xs : Bytes (64*2)) (s : Slice U8) (hs : s.val = xs.toList.map byte) :
    sampling.sample_from_binomial_distribution_2 ops s
      ⦃ r => Centered 2 (samplePolyCBD 2 xs) r ⦄ := by
  unfold sampling.sample_from_binomial_distribution_2
  step with makeChunks s 4#usize (by scalar_tac) as ⟨u, hu⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  step with loop2 xs s hs u hu as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with store xs a ha as ⟨x, hx⟩
  step with clear a
  exact hx

theorem loop3 (xs : Bytes (64*3)) (s : Slice U8) (hs : s.val = xs.toList.map byte)
    (u : Chunks) (hu : remaining s 3#usize (by scalar_tac) 0 u) :
    sampling.sample_from_binomial_distribution_3_loop0 ⟨u, 0#usize⟩ (Array.repeat 256#usize 0#i16)
      ⦃ a => Prefix (delta xs 3) 256 a ⦄ := by
  have eq : (fun (t, a) => sampling.sample_from_binomial_distribution_3_loop0.body t a) =
      each chunksIt process3 := by
    funext ⟨t, a⟩
    unfold sampling.sample_from_binomial_distribution_3_loop0.body each
    dsimp only
    congr 1
    funext ⟨o, r⟩
    rcases o with _ | ⟨j, b⟩ <;> rfl
  unfold sampling.sample_from_binomial_distribution_3_loop0
  rw [eq]
  refine chunksBy (src xs) 0 64 (by decide) s 3#usize (by scalar_tac) (by simp [hs])
    (reads xs s hs) u hu (fun i => Prefix (delta xs 3) (4*i)) _
    (by intro j hj; omega) process3 ?_
  intro k b r a hk len hr ha
  rw [Nat.zero_add] at hr
  exact process3_spec xs k b r a hk len hr ha

theorem sample3Spec (xs : Bytes (64*3)) (s : Slice U8) (hs : s.val = xs.toList.map byte) :
    sampling.sample_from_binomial_distribution_3 ops s
      ⦃ r => Centered 3 (samplePolyCBD 3 xs) r ⦄ := by
  unfold sampling.sample_from_binomial_distribution_3
  step with makeChunks s 3#usize (by scalar_tac) as ⟨u, hu⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_tc_ok]
  step with loop3 xs s hs u hu as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step with store xs a ha as ⟨x, hx⟩
  step with clear a
  exact hx

theorem cbd [p : Params] : Noise.CBD (Centered eta1) := by
  intro xs s hs
  have e₂ : UScalar.cast .U32 2#usize = 2#u32 := by scalar_tac
  have e₃ : UScalar.cast .U32 3#usize = 3#u32 := by scalar_tac
  rcases p with ⟨_ | _ | _⟩ <;>
    simp only [sampling.sample_from_binomial_distribution, KeyGeneration.config, lift,
      bind_tc_ok, e₂, e₃]
  · exact spec_imp_exists (sample3Spec xs s hs)
  · exact spec_imp_exists (sample2Spec xs s hs)
  · exact spec_imp_exists (sample2Spec xs s hs)

end Zswap.Equivalence.Libcrux.Binomial
