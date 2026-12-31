import MLKEM.Equivalence.Libcrux.KEM.Decapsulation

/-! Secret key decoding retains raw 12-bit values. Capture the full
0 to 4095 range for the dot product, together with equality modulo q. -/

namespace MLKEM.Equivalence.Libcrux.Decapsulation
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable KeyGeneration
open Matrix (K rankEq)
open Encryption (sizes)

variable [p : Params]

def RawRing (b : PKVec) (i : Nat) (x : RE) : Prop :=
  Filled (fun j => Lanes (fun k => Raw b (16*(16*i+j)+k))) 16 x.coefficients.val

theorem readSecretRing (b : PKVec) (i : Nat) (hi : i < kvec) (s : Slice U8)
    (hs : s.val.length = 384) (hr : Reads b (384*i) s) :
    serialize.deserialize_to_uncompressed_ring_element ops s ⦃ r => RawRing b i r ⦄ := by
  unfold serialize.deserialize_to_uncompressed_ring_element
  rw [zero, bind_ok]
  step with makeChunks s 24#usize (by scalar_tac) as ⟨u, hu⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  let f : Usize → Slice U8 → Enum Chunks → RE → Result (EnumFlow Chunks RE) :=
    (fun j bytes r x => do
      let v ← ops.deserialize_12 bytes
      let a ← Array.update x.coefficients j v
      .ok (.cont (r, ⟨a⟩)))
  have eq : (fun (u, x) => serialize.deserialize_to_uncompressed_ring_element_loop.body ops u x) =
      each chunksIt f := by
    funext ⟨u, x⟩
    unfold serialize.deserialize_to_uncompressed_ring_element_loop.body each
    dsimp only
    congr 1
    funext ⟨o, r⟩
    rcases o with _ | ⟨j, t⟩ <;> rfl
  unfold serialize.deserialize_to_uncompressed_ring_element_loop
  rw [eq]
  apply chunks b (384*i) 16 (by decide) s 24#usize (by scalar_tac)
    (by simpa using hs) hr u hu
    (fun n (x : RE) => Filled (fun j => Lanes (fun k => Raw b (16*(16*i+j)+k))) n x.coefficients.val)
    zeroRE (by intro j hj; omega)
    f
  intro j bytes r x hj hl hin hx
  unfold f
  have off : 16*i+j.val < 16*kvec := by omega
  have w : (24#usize).val = 24 := by scalar_tac
  rw [w, show 384*i+24*j.val = 24*(16*i+j.val) by omega] at hin
  step with decodeBlock b _ off bytes (hl.trans w) hin as ⟨v, hv⟩
  step as ⟨a, ha⟩
  subst a
  refine ⟨_, rfl, ?_⟩
  rw [Array.set_val_eq]
  exact fill hx rfl hv

def SecretRep (s : PKVec) (x : KeyGeneration.Rings) := Filled (RawRing s) kvec x.val

theorem readSecret (s : PKVec) (initial : KeyGeneration.Rings) :
    ind_cpa.deserialize_vector ops (pack s (config p).size).to_slice initial
      ⦃ r => SecretRep s r ⦄ := by
  let src := (pack s (config p).size).to_slice
  have layout : src.val = s.toList.map byte := by simp [src, pack]
  have len : src.val.length = 384*kvec := by simp [layout]
  have read : Reads s 0 src := by
    intro i hi
    have hi' : i < 384*kvec := by omega
    rw [layout, getElem!_pos (s.toList.map byte) i (by simpa using hi'),
      List.getElem_map, Vector.getElem_toList, Nat.zero_add,
      Packing.input, Packing.getD _ _ hi']
    rfl
  unfold ind_cpa.deserialize_vector ind_cpa.deserialize_vector_loop
  apply Matrix.forRange K _ (fun n (x : KeyGeneration.Rings) => Filled (RawRing s) n x.val)
    _ _ (by intro i hi; omega)
  · intro r y _ _ hn h
    simp only [ind_cpa.deserialize_vector_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, fun i hi => h i (by rw [rankEq]; exact hi)⟩
  · intro r r' y lt _ hn h
    simp only [ind_cpa.deserialize_vector_loop.body, hn, bind_ok, uncurry_apply_pair]
    have hi : r.start.val < kvec := by rw [← rankEq]; exact lt
    have size := (config p).size
    step with bytesPer as ⟨w, hw⟩
    step as ⟨lo, hlo⟩
    step as ⟨i, hinc⟩
    step as ⟨stop, hstop⟩
    step as ⟨t, ht, hl⟩
    have off : lo.val = 384*r.start.val := by rw [hlo, hw, Nat.mul_comm]
    have endEq : stop.val = 384*(r.start.val+1) := by rw [hstop, hw, hinc, Nat.mul_comm]
    have bytes : t.val.length = 384 := by scalar_tac
    have ok : Reads s (384*r.start.val) t := by
      intro j hj
      change t.val = src.val.slice lo.val stop.val at ht
      rw [sliceGet ht (by omega) j (by omega), read _ (by omega), off, Nat.zero_add]
    step with readSecretRing s _ hi t bytes ok as ⟨x, hx⟩
    step as ⟨a, ha⟩
    subst a
    refine ⟨_, rfl, ?_⟩
    rw [Array.set_val_eq]
    exact fill h rfl hx

def UnpackedSpec : Prop :=
  ∀ (s : PKVec) (a : KeyGeneration.Rings) (ct : Ciphertext), SecretRep s a →
    ind_cpa.decrypt_unpacked sizes.c1 sizes.u sizes.v ops (⟨a⟩ : Priv)
      ((portable p).packCt ct).value = .ok (packSeed (Models.Functional.KPKE.decrypt s ct))

theorem fromUnpacked (correct : UnpackedSpec) : DecryptSpec := by
  intro s ct
  have init : core.array.from_fn K
      (ind_cpa.decrypt.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement
        K (portable p).ctSize sizes.c1 sizes.u sizes.v ops) () = .ok emptyRings := initError
  obtain ⟨a, eq, ok⟩ := spec_imp_exists (readSecret s emptyRings)
  unfold ind_cpa.decrypt
  rw [init, bind_ok, eq, bind_ok]
  exact correct s a ct ok

end MLKEM.Equivalence.Libcrux.Decapsulation
