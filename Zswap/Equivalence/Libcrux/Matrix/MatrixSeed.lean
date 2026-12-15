import Zswap.Equivalence.Libcrux.Matrix.MatrixPack

/-! Derive each SHAKE128 input from the padded seed and two indices. -/

namespace Zswap.Equivalence.Libcrux.Matrix
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

variable {k : Usize}

abbrev Padded := Arr U8 34#usize

def PaddedSeed (rho : Seed) (a : Padded) :=
  a.val = rho.toList.map byte ++ [0#u8, 0#u8]

theorem pad (rho : Seed) (s : Slice U8) (hs : s.val = rho.toList.map byte) :
    utils.into_padded_array 34#usize s ⦃ r => PaddedSeed rho r ⦄ := by
  have len : s.val.length = 32 := by simp [hs]
  unfold utils.into_padded_array
  step as ⟨_, _, _, _, back⟩
  step as ⟨t, ht⟩
  rw [PaddedSeed, back, ht, hs]
  simp [List.setSlice!, Array.repeat_val]

theorem castByte (i : Usize) :
    UScalar.cast .U8 i = byte i.val.toUInt8 := by
  rw [UScalar.eq_equiv]
  change (i.bv.setWidth 8).toNat = (UInt8.ofNat i.val).toNat
  rw [BitVec.toNat_setWidth]
  rfl

def encoded (rho : Seed) (i j : Nat) :=
  (rho.toList ++ [i.toUInt8, j.toUInt8]).map byte

theorem putIndex (rho : Seed) (a : Padded) (ha : PaddedSeed rho a) (i j : Usize) :
    ((a.set 32#usize (UScalar.cast .U8 i)).set 33#usize (UScalar.cast .U8 j)).val =
      encoded rho i.val j.val := by
  rw [Array.set_val_eq, Array.set_val_eq, ha, castByte, castByte]
  rw [List.set_append_right _ _ (by simp), List.set_append_right _ _ (by simp)]
  simp [encoded]

theorem seeds (rho : Seed) (a : Padded) (ha : PaddedSeed rho a) (i : Usize) :
    matrix.sample_matrix_A_loop0_loop0 ⟨0#usize, k⟩ i (Array.repeat k a) ⦃ r =>
      ∀ j, (atIdx r j).val = encoded rho i.val j.val ⦄ := by
  let inv := fun n (v : Batch k 34#usize) =>
    Across n (fun j => atIdx v j = a) (fun j => (atIdx v j).val = encoded rho i.val j.val)
  unfold matrix.sample_matrix_A_loop0_loop0
  apply forRange k _ inv _ _ (by simp [inv, Across, atRepeat])
  · rintro r y _ _ hn h
    simp only [matrix.sample_matrix_A_loop0_loop0.body, hn, bind_tc_ok]
    exact ⟨_, rfl, fun j => by simpa [j.isLt] using h j⟩
  · intro r r' y lt _ hn h
    simp only [matrix.sample_matrix_A_loop0_loop0.body, hn, bind_tc_ok]
    step
    step as ⟨u, b, hu, hb⟩
    simp only [lift, bind_tc_ok]
    step as ⟨v, hv⟩
    step
    step as ⟨w, c, hw, hc⟩
    step as ⟨x, hx⟩
    let j : Fin k.val := ⟨r.start.val, lt⟩
    change u = atIdx y j at hu
    change w = atIdx (b v) j at hw
    have old : atIdx y j = a := by simpa [j] using h j
    subst c b x w v u
    refine ⟨_, rfl, ?_⟩
    apply acrossNext (i := r.start) lt h
    · simp only [atSet, j, if_true]
      rw [old]
      exact putIndex _ _ ha _ _
    · intro l ne
      simp only [atSet, if_neg ne, iff_self, and_self]

theorem cloneSeed (a : Padded) : core.array.CloneArray.clone core.clone.CloneU8 a = .ok a := by
  have sp : core.array.CloneArray.clone core.clone.CloneU8 a ⦃ r => r = a ⦄ := by
    step as ⟨r, h⟩
    exact h.symm
  obtain ⟨_, eq, rfl⟩ := spec_imp_exists sp
  exact eq

theorem sampleRow [Keccak] (hashes : Shake128Agreement) (hk : Valid k)
    (rho : Seed) (i : Usize) (b : Batch k 34#usize)
    (hb : ∀ j, (atIdx b j).val = encoded rho i.val j.val) :
    Sim (fun j => Models.Functional.sampleNTT rho i.val j.val) Rep
      (sampling.sample_from_xof ops (KeyGeneration.hasher k) b) := by
  apply sampleXof hashes hk b (fun j => initXof rho i.val j.val)
  intro j
  unfold initXof readBytes
  change _ = Keccak.shake128Absorb ((atIdx b j).val.map _)
  rw [hb, encoded, List.map_map, show (fun b : U8 => UInt8.ofBitVec b.bv) ∘ byte = id by rfl, List.map_id]

end Zswap.Equivalence.Libcrux.Matrix
