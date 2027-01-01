import MLKEM.Equivalence.Libcrux.KeyGen.KeySteps

/-! Rust increments the final byte once per stream. The batched SHAKE256
call produces the bytes for consecutive pure PRF nonces. -/

namespace MLKEM.Equivalence.Libcrux.Noise
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable KeyGeneration Matrix
open Models.Libcrux.hash_functions.portable

variable {k size : Usize}

def Input (sigma : Seed) (nonce : Nat) (a : PrfSeed) :=
  a.val = (sigma.toList ++ [nonce.toUInt8]).map byte

theorem byteVal (i : Nat) (h : i < 256) : (byte i.toUInt8).val = i := by
  change (BitVec.ofNat 8 i).toNat = i
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem inputs (sigma : Seed) (start : Nat) (le : start+k.val < 256) :
    utils.prf_input_inc (Array.repeat k (prfInput sigma)) (byte start.toUInt8) ⦃ r =>
      r.1 = byte (start+k.val).toUInt8 ∧ ∀ j, Input sigma (start+j.val) (atIdx r.2 j) ⦄ := by
  let inv := fun n (v : Batch k 33#usize × U8) =>
    v.2 = byte (start+n).toUInt8 ∧ Across n (fun j => atIdx v.1 j = prfInput sigma)
      (fun j => Input sigma (start+j.val) (atIdx v.1 j))
  unfold utils.prf_input_inc utils.prf_input_inc_loop
  apply forRange k _ inv _ _ (by simp [inv, Across, atRepeat])
  · rintro r ⟨y, b⟩ _ _ hn ⟨hb, h⟩
    simp only [utils.prf_input_inc_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hb, fun j => by simpa [j.isLt] using h j⟩
  · rintro r r' ⟨y, b⟩ lt _ hn ⟨hb, h⟩
    simp only [utils.prf_input_inc_loop.body, hn, bind_ok, uncurry_apply_pair]
    have val : b.val = start+r.start.val := by
      change b = _ at hb
      rw [hb, byteVal _ (by omega)]
    step as ⟨u, back, hu, hb'⟩
    step as ⟨x, hx⟩
    step as ⟨c, hc⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [UScalar.eq_equiv, byteVal _ (by omega)]
      scalar_tac
    · let j : Fin k.val := ⟨r.start.val, lt⟩
      change u = atIdx y j at hu
      have old : atIdx y j = prfInput sigma := by simpa [j] using h j
      rw [old] at hu
      subst back x u
      apply acrossNext (i := r.start) lt h
      · simp only [Input, atSet, if_true, Array.set_val_eq]
        change b = _ at hb
        rw [hb]
        simp [prfInput, List.set_append_right]
      · intro l ne
        simp only [atSet, if_neg ne, iff_self, and_self]

variable [Keccak]

def BytesFor (eta : Nat) (sigma : Seed) (nonce : Nat) (a : Buffer size) :=
  a.val = (prf eta sigma nonce).toList.map byte

theorem batchPrf (h : HashAgreement) (hk : Valid k) (eta : Nat) (len : size.val = 64*eta)
    (sigma : Seed) (start : Nat) (src : Batch k 33#usize)
    (hs : ∀ j, Input sigma (start+j.val) (atIdx src j)) :
    PRFxN size src ⦃ r => ∀ j, BytesFor eta sigma (start+j.val) (atIdx r j) ⦄ := by
  let inv := fun n (v : Batch k size) =>
    ∀ j : Fin k.val, j.val < n → BytesFor eta sigma (start+j.val) (atIdx v j)
  unfold PRFxN PRFxN_loop
  rw [checkRank _ hk, bind_ok]
  apply forRange k _ inv _ _ (by intro j hj; omega)
  · rintro r y _ _ hn hy
    simp only [PRFxN_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, fun j => hy j j.isLt⟩
  · intro r r' y lt _ hn hy
    simp only [PRFxN_loop.body, hn, bind_ok, uncurry_apply_pair]
    step as ⟨a, back, _, hb⟩
    step as ⟨s, next, hs', hn'⟩
    step as ⟨b, he⟩
    let j : Fin k.val := ⟨r.start.val, lt⟩
    have read : readBytes b.to_slice = sigma.toList ++ [(start+j.val).toUInt8] := by
      change b = atIdx src j at he
      unfold readBytes
      rw [Array.val_to_slice]
      rw [he, hs j, List.map_map]
      exact List.map_id _
    obtain ⟨out, eq, bytes⟩ := h.shake s b.to_slice
    have dst : s.val.length = 64*eta := by rw [hs', a.property, len]
    rw [read, dst] at bytes
    have sizeEq : out.val.length = size.val := by rw [bytes, List.length_map, Vector.length_toList, len]
    simp only [lift, bind_ok, eq, spec_ok, hb, hn']
    refine ⟨_, rfl, ?_⟩
    intro i hi
    rw [atSet]
    split
    · have e : i = j := Fin.ext (by assumption)
      subst i
      simpa only [BytesFor, Array.from_slice, dite_eq_left sizeEq, Array.from_val, prf] using bytes
    · exact hy i (by omega)

theorem prepare (h : HashAgreement) (hk : Valid k) (eta : Nat) (len : size.val = 64*eta)
    (sigma : Seed) (start : Nat) (le : start+k.val < 256) :
    ∃ src dst,
      utils.prf_input_inc (Array.repeat k (prfInput sigma)) (byte start.toUInt8) =
        .ok (byte (start+k.val).toUInt8, src) ∧
      (hasher k).PRFxN (LEN := size) src = .ok dst ∧
      ∀ j, BytesFor eta sigma (start+j.val) (atIdx dst j) := by
  obtain ⟨⟨b, src⟩, eq, hb, hs⟩ := spec_imp_exists (inputs sigma start le)
  change b = _ at hb
  subst b
  obtain ⟨dst, ret, good⟩ := spec_imp_exists (batchPrf h hk eta len sigma start src hs)
  exact ⟨src, dst, eq, ret, good⟩

end MLKEM.Equivalence.Libcrux.Noise
