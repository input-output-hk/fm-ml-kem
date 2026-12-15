import Zswap.Equivalence.Libcrux.KeyGen.KeySerialize

/-! The encryption path decodes all input keys modulo q and expands
the transposed matrix. The seed field in the unpacked key stays unused. -/

namespace Zswap.Equivalence.Libcrux.Encryption
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable KeyGeneration
open Matrix (K rankEq)

variable [p : Params]

theorem decode (b : PKVec) (s : Slice U8) (hs : s.val = b.toList.map byte) :
    serialize.deserialize_ring_elements_reduced ops s emptyRings
      ⦃ r => Noise.VecRep Matrix.Rep (decode12Vec b) r ⦄ := by
  have hr : Reads b 0 s := by
    intro i hi
    have hi' : i < 384*kvec := by simpa [hs] using hi
    rw [hs, getElem!_pos (b.toList.map byte) i (by simpa using hi'),
      List.getElem_map, Vector.getElem_toList, Nat.zero_add,
      Packing.input, Packing.getD _ _ hi']
    rfl
  have sp := readKey b K rankEq s (by simp [hs]) hr
  have init : core.array.from_fn K (initFn K) () = .ok emptyRings := initError
  unfold serialize.deserialize_ring_elements_reduced_out at sp
  rw [init, bind_tc_ok] at sp
  apply spec_mono sp
  intro a ha i
  have hi : i.val < kvec := by rw [← rankEq]; exact i.isLt
  have hi' : i.val < a.val.length := by rw [a.property]; exact i.isLt
  intro j hj hj' k hk
  have eq := ha i.val hi hi' j hj hj' k hk
  have hidx : 16*(16*i.val+j)+k = 256*i.val+(j*16+k) := by omega
  have bound : 256*i.val+(j*16+k) < 256*kvec := by omega
  dsimp only at eq
  rw [Good, hidx, Packing.digit, Packing.getD _ _ bound, Packing.coeffs, Vector.getElem_ofFn] at eq
  simp only [show (256*i.val+(j*16+k))/256 = i.val by omega,
    show (256*i.val+(j*16+k))%256 = j*16+k by omega, Packing.getD _ _ hi] at eq
  exact eq

theorem fields (b : PKVec) (rho : Seed) (pk : Slice U8)
    (layout : pk.val = (b.toList ++ rho.toList).map byte) :
    let n := (config p).privateSize
    ∃ s t, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        pk { «end» := n } = .ok s ∧ s.val = b.toList.map byte ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
        pk { start := n } = .ok t ∧ t.val = rho.toList.map byte := by
  let n := (config p).privateSize
  have endIdx : n.val = b.toList.length := by simp [n, (config p).size]
  have len : n.val ≤ pk.val.length := by rw [layout, endIdx]; simp
  have first : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      pk { «end» := n } ⦃ r => r.val = b.toList.map byte ⦄ := by
    step as ⟨s, hs⟩
    rw [hs]
    simp [List.slice, layout, endIdx]
  have last : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      pk { start := n } ⦃ r => r.val = rho.toList.map byte ⦄ := by
    step as ⟨t, ht⟩
    rw [ht]
    simp [layout, endIdx]
  obtain ⟨s, eq, hs⟩ := spec_imp_exists first
  obtain ⟨t, ret, ht⟩ := spec_imp_exists last
  exact ⟨s, t, eq, hs, ret, ht⟩

variable [Keccak]

def PublicRep (b : PKVec) (m : PolyMat) (y : Pub) :=
  Noise.VecRep Matrix.Rep (decode12Vec b) y.t_as_ntt ∧ Matrix.Represents m y.A

noncomputable def unpack (pk : PublicKey) :=
  ind_cpa.build_unpacked_public_key (config p).privateSize ops (hasher K)
    ((portable p).packEk pk).value.to_slice

theorem unpackKey (h : Shake128Agreement) (pk : PublicKey) :
    match Models.Functional.matrix pk.2 true with
    | none => unpack pk = Result.div
    | some m => ∃ y, unpack pk = Result.ok y ∧ PublicRep pk.1 m y := by
  let src := ((portable p).packEk pk).value.to_slice
  have layout : src.val = (pk.1.toList ++ pk.2.toList).map byte := by
    change (pk.1 ++ pk.2).toList.map byte = _
    rw [Vector.toList_append]
  obtain ⟨s, t, first, hs, last, ht⟩ := fields pk.1 pk.2 src layout
  obtain ⟨x, eq, hx⟩ := spec_imp_exists (decode pk.1 s hs)
  obtain ⟨a, pad, ha⟩ := spec_imp_exists (Matrix.pad pk.2 t ht)
  have matrixEq := Matrix.sampleMatrix h pk.2 false a ha initialPub.A
  simp only [Bool.not_false, Matrix.Matches] at matrixEq
  change serialize.deserialize_ring_elements_reduced ops s initialPub.t_as_ntt = _ at eq
  unfold unpack ind_cpa.build_unpacked_public_key
  rw [initialPublic, bind_tc_ok]
  unfold ind_cpa.build_unpacked_public_key_mut
  rw [first, bind_tc_ok, eq, bind_tc_ok, last, bind_tc_ok, pad, bind_tc_ok]
  cases e : Models.Functional.matrix pk.2 true with
  | none =>
    rw [e] at matrixEq
    dsimp only at matrixEq ⊢
    rw [matrixEq]
    rfl
  | some m =>
    rw [e] at matrixEq
    obtain ⟨v, ret, rep⟩ := matrixEq
    rw [ret, bind_tc_ok]
    exact ⟨_, rfl, hx, rep⟩

end Zswap.Equivalence.Libcrux.Encryption
