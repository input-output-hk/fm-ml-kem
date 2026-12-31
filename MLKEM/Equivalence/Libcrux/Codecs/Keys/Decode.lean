import MLKEM.Equivalence.Libcrux.Codecs.Keys.Chunks

/-! Refine the two nested decoding loops. Each completed array entry
contains canonical coefficients at the corresponding positions in the
pure decoded vector. Unwritten entries have no invariant. -/

namespace MLKEM.Equivalence.Libcrux.Portable
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Packing

def Filled {α : Type} (P : Nat → α → Prop) (n : Nat) (xs : List α) : Prop :=
  ∀ i, i < n → ∀ h : i < xs.length, P i xs[i]

theorem fill {α : Type} {P : Nat → α → Prop} {n i : Nat} {xs : List α} {x : α}
    (h : Filled P n xs) (hi : i = n) (hx : P n x) :
    Filled P (n+1) (xs.set i x) := by
  subst i
  intro j hj hj'
  by_cases e : n = j
  · subst j; rw [List.getElem_set_self]; exact hx
  · rw [List.getElem_set_ne e]
    exact h j (by omega) _

theorem bytesPer : constants.BYTES_PER_RING_ELEMENT ⦃ r => r.val = 384 ⦄ := by
  unfold constants.BYTES_PER_RING_ELEMENT constants.BITS_PER_RING_ELEMENT
    constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

theorem ranked (k : Usize) (hk : k.val ≤ 4) :
    constants.ranked_bytes_per_ring_element k ⦃ r => r.val = 384*k.val ⦄ := by
  unfold constants.ranked_bytes_per_ring_element constants.BITS_PER_RING_ELEMENT
    constants.COEFFICIENTS_IN_RING_ELEMENT
  step*

def zeroRE : RE := ⟨Array.repeat 16#usize ⟨Array.repeat 16#usize 0#i16⟩⟩

theorem zeroVector : ops.ZERO = .ok ⟨Array.repeat 16#usize 0#i16⟩ := by
  change vector.portable.vector_type.zero = _
  simp only [vector.portable.vector_type.zero,
    Array.Insts.Libcrux_secretsTraitsClassifyArray.classify, bind_ok]

theorem zero : polynomial.PolynomialRingElement.ZERO ops = .ok zeroRE := by
  unfold polynomial.PolynomialRingElement.ZERO
  rw [zeroVector, bind_ok]
  rfl

theorem initArray (k : Usize) (f : core.ops.function.FnMut Unit Usize RE)
    (h : ∀ i, f.call_mut () i = .ok (zeroRE, ())) :
    core.array.from_fn k f () = .ok (Array.repeat k zeroRE) := by
  have step (i : Usize) (g : Unit) (_ : i.val < k.val) (_ : True) :
      f.call_mut g i ⦃ r _ => r = zeroRE ∧ True ⦄ := by
    rw [h, spec_ok]
    exact ⟨rfl, trivial⟩
  obtain ⟨a, eq, ha⟩ := spec_imp_exists (core.array.from_fn.spec k f ()
    (fun _ _ => True) (fun _ r => r = zeroRE) trivial step)
  rw [eq]
  apply congrArg Result.ok
  apply Aeneas.Std.Array.ext
  rw [Array.repeat_val]
  apply List.ext_getElem (by simp)
  intro j hj _
  rw [ha j hj, List.getElem_replicate]

variable [Params]

theorem rank : kvec ≤ 4 := by unfold kvec; split <;> decide

def RingOk (b : PKVec) (i : Nat) (x : RE) : Prop :=
  Filled (fun j => Lanes (fun k => Good b (16*(16*i+j)+k))) 16 x.coefficients.val

theorem readRing (b : PKVec) (i : Nat) (hi : i < kvec) (s : Slice U8)
    (hs : s.val.length = 384) (hr : Reads b (384*i) s) :
    serialize.deserialize_to_reduced_ring_element ops s ⦃ r => RingOk b i r ⦄ := by
  unfold serialize.deserialize_to_reduced_ring_element
  rw [zero, bind_ok]
  step with makeChunks s 24#usize (by scalar_tac) as ⟨u, hu⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  let f : Usize → Slice U8 → Enum Chunks → RE → Result (EnumFlow Chunks RE) :=
    (fun j bytes r x => do
      let v ← ops.deserialize_12 bytes
      let t ← ops.cond_subtract_3329 v
      let a ← Array.update x.coefficients j t
      .ok (.cont (r, ⟨a⟩)))
  have eq : (fun (u,x) => serialize.deserialize_to_reduced_ring_element_loop.body ops u x) =
      each chunksIt f := by
    funext ⟨u,x⟩
    unfold serialize.deserialize_to_reduced_ring_element_loop.body each
    dsimp only
    congr 1
    funext ⟨o,r⟩
    rcases o with _ | ⟨j,t⟩ <;> rfl
  unfold serialize.deserialize_to_reduced_ring_element_loop
  rw [eq]
  apply chunks b (384*i) 16 (by decide) s 24#usize (by scalar_tac)
    (by simpa using hs) hr u hu
    (fun n (x : RE) => Filled (fun j => Lanes (fun k => Good b (16*(16*i+j)+k))) n x.coefficients.val)
    zeroRE (by intro j hj; omega)
    f
  intro j bytes r x hj hl hin hx
  unfold f
  have off : 16*i+j.val < 16*kvec := by omega
  have w : (24#usize).val = 24 := by scalar_tac
  rw [w, show 384*i+24*j.val = 24*(16*i+j.val) by omega] at hin
  step with decodeBlock b _ off bytes (hl.trans w) hin as ⟨v,hv⟩
  step with reduce b _ v hv as ⟨t,ht⟩
  step as ⟨a,ha⟩
  subst a
  refine ⟨_, rfl, ?_⟩
  rw [Array.set_val_eq]
  exact fill hx rfl ht

abbrev initFn (k : Usize) :=
  serialize.deserialize_ring_elements_reduced_out.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement
    k ops

omit [Params] in
theorem init (k : Usize) : core.array.from_fn k (initFn k) () ⦃ _ => True ⦄ := by
  rw [initArray k (initFn k) (by
    intro i
    change Aeneas.Std.bind (polynomial.PolynomialRingElement.ZERO ops) (fun x => Result.ok (x, ())) = _
    rw [zero, bind_ok]), spec_ok]
  trivial

theorem readKey (b : PKVec) (k : Usize) (hk : k.val = kvec) (s : Slice U8)
    (hs : s.val.length = 384*kvec) (hr : Reads b 0 s) :
    serialize.deserialize_ring_elements_reduced_out k ops s ⦃ r => Filled (RingOk b) kvec r.val ⦄ := by
  unfold serialize.deserialize_ring_elements_reduced_out
  step with init k as ⟨a⟩
  unfold serialize.deserialize_ring_elements_reduced
  step with bytesPer as ⟨w, hw⟩
  step with makeChunks s w (by omega) as ⟨u, hu⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  let f : Usize → Slice U8 → Enum Chunks → Aeneas.Std.Array RE k →
      Result (EnumFlow Chunks (Aeneas.Std.Array RE k)) :=
    fun i bytes r x => do
      let v ← serialize.deserialize_to_reduced_ring_element ops bytes
      let t ← Array.update x i v
      .ok (.cont (r,t))
  have eq : (fun (u,x) => serialize.deserialize_ring_elements_reduced_loop.body (K := k) ops u x) =
      each chunksIt f := by
    funext ⟨u,x⟩
    unfold serialize.deserialize_ring_elements_reduced_loop.body each
    dsimp only
    congr 1
    funext ⟨o,r⟩
    rcases o with _ | ⟨j,t⟩ <;> rfl
  unfold serialize.deserialize_ring_elements_reduced_loop
  rw [eq]
  apply chunks b 0 kvec (by have := rank; omega) s w (by omega)
    (by rw [hw, hs]) hr u hu
    (fun n (x : Aeneas.Std.Array RE k) => Filled (RingOk b) n x.val) a (by intro j hj; omega) f
  intro i bytes r x hi hl hin hx
  unfold f
  rw [hw, Nat.zero_add] at hin
  step with readRing b _ hi bytes (hl.trans hw) hin as ⟨v,hv⟩
  step as ⟨t,ht⟩
  subst t
  refine ⟨_, rfl, ?_⟩
  rw [Array.set_val_eq]
  exact fill hx rfl hv

end MLKEM.Equivalence.Libcrux.Portable
