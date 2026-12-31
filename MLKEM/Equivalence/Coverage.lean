import MLKEM.Equivalence.Complete

/-! Every correctly sized Rust input comes from exactly one model input.
No range or key validity restriction is hidden in the packing functions. -/

namespace MLKEM.Equivalence.Statements
open Models.Gaudi Models.Libcrux.types
open Aeneas.Std (Usize U8)

theorem packBijective {n : Nat} {size : Usize} (h : n = size.val) :
    Function.Bijective (fun b : Bytes n => pack b h) := by
  let read := fun b : U8 => UInt8.ofBitVec b.bv
  have left : read ∘ byte = id := rfl
  have right : byte ∘ read = id := rfl
  constructor
  · intro a b eq
    have e := congrArg (fun x : Buffer size => x.val.map read) eq
    apply Vector.toList_inj.mp
    simpa [pack,List.map_map,left] using e
  · intro b
    let x : Bytes n := ⟨(b.val.map read).toArray, by simp [h]⟩
    refine ⟨x, ?_⟩
    apply Aeneas.Std.Array.ext
    simp [pack,x,List.map_map,right]

theorem joinBijective (m n : Nat) :
    Function.Bijective (fun p : Bytes m × Bytes n => p.1 ++ p.2) := by
  constructor
  · rintro ⟨x,y⟩ ⟨a,b⟩ h
    obtain ⟨rfl,rfl⟩ := Vector.append_inj (xs₁ := x) (ys₁ := y) (xs₂ := a) (ys₂ := b) h
    rfl
  · intro b
    refine ⟨((b.take m).cast (by omega), (b.drop m).cast (by omega)), ?_⟩
    apply Vector.toList_inj.mp
    simp only [Vector.toList_append,Vector.toList_cast,Vector.toList_take,Vector.toList_drop,
      List.take_append_drop]

theorem seedBijective : Function.Bijective packSeed := packBijective _
theorem coinsBijective : Function.Bijective (Function.uncurry packCoins) :=
  (packBijective (n := 32+32) (size := 64#usize) (by scalar_tac)).comp (joinBijective 32 32)

variable [p : Params]

theorem publicBijective : Function.Bijective (publicBytes (p := p)) := joinBijective _ _

theorem ekBijective (api : Portable p) : Function.Bijective api.packEk := by
  have h := (packBijective api.ekLength).comp publicBijective
  constructor
  · intro x y e
    exact h.1 (congrArg MlKemPublicKey.value e)
  · rintro ⟨b⟩
    obtain ⟨pk,rfl⟩ := h.2 b
    exact ⟨pk,rfl⟩

theorem ctBijective (api : Portable p) : Function.Bijective api.packCt := by
  have h := (packBijective api.ctLength).comp (joinBijective (32*du*kvec) (32*dv))
  constructor
  · intro x y e
    exact h.1 (congrArg MlKemCiphertext.value e)
  · rintro ⟨b⟩
    obtain ⟨ct,rfl⟩ := h.2 b
    exact ⟨ct,rfl⟩

theorem dkBijective (api : Portable p) : Function.Bijective api.packDk := by
  have h := packBijective api.dkLength
  constructor
  · rintro ⟨s,pk,d,z⟩ ⟨t,q,e,w⟩ eq
    have bytes : s ++ publicBytes pk ++ d ++ z = t ++ publicBytes q ++ e ++ w :=
      h.1 (congrArg MlKemPrivateKey.value eq)
    obtain ⟨e₁,rfl⟩ := Vector.append_inj bytes
    obtain ⟨e₂,rfl⟩ := Vector.append_inj e₁
    obtain ⟨rfl,ep⟩ := Vector.append_inj e₂
    exact congrArg (fun k => (s,k,d,z)) (publicBijective.1 ep)
  · rintro ⟨b⟩
    obtain ⟨bytes,rfl⟩ := h.2 b
    obtain ⟨⟨front,z⟩,rfl⟩ := (joinBijective _ 32).2 bytes
    obtain ⟨⟨keys,d⟩,rfl⟩ := (joinBijective _ 32).2 front
    obtain ⟨⟨s,t⟩,rfl⟩ := (joinBijective (384*kvec) (384*kvec+32)).2 keys
    obtain ⟨pk,rfl⟩ := publicBijective.2 t
    exact ⟨(s,pk,d,z),rfl⟩

theorem pairBijective (api : Portable p) : Function.Bijective api.packPair := by
  constructor
  · intro x y e
    exact Prod.ext ((ekBijective api).1 (congrArg MlKemKeyPair.pk e))
      ((dkBijective api).1 (congrArg MlKemKeyPair.sk e))
  · rintro ⟨sk,pk⟩
    obtain ⟨s,rfl⟩ := (dkBijective api).2 sk
    obtain ⟨k,rfl⟩ := (ekBijective api).2 pk
    exact ⟨(k,s),rfl⟩

end MLKEM.Equivalence.Statements

namespace MLKEM.Equivalence
open Models.Gaudi Statements Libcrux Models.Libcrux.types
open Aeneas.Std (Result)

private theorem neverFails {α β : Type} (f : α → β) (o : Option α) (e : Aeneas.Std.Error) :
    rustResult f o ≠ .fail e := by cases o <;> simp [rustResult]

/-- Quantify over arbitrary extracted buffers directly. Matrix sampling
may diverge, but no public operation can return an Aeneas error. -/
theorem noFailure [p : Params] [Keccak] (h : HashAgreement)
    (coins : Buffer 64#usize) (m : Buffer 32#usize)
    (pk : MlKemPublicKey (portable p).ekSize)
    (sk : MlKemPrivateKey (portable p).dkSize)
    (ct : MlKemCiphertext (portable p).ctSize) (e : Aeneas.Std.Error) :
    (portable p).keygen coins ≠ .fail e ∧
    (portable p).encaps pk m ≠ .fail e ∧
    (portable p).decaps sk ct ≠ .fail e ∧
    (portable p).checkEk pk ≠ .fail e ∧
    (portable p).checkDk sk ct ≠ .fail e := by
  obtain ⟨⟨d,z⟩,rfl⟩ := coinsBijective.2 coins
  obtain ⟨msg,rfl⟩ := seedBijective.2 m
  obtain ⟨k,rfl⟩ := (ekBijective (portable p)).2 pk
  obtain ⟨s,rfl⟩ := (dkBijective (portable p)).2 sk
  obtain ⟨c,rfl⟩ := (ctBijective (portable p)).2 ct
  rw [Function.uncurry, rustToPure.keygen h, rustToPure.encapsulate h,
    rustToPure.decapsulate h, validatePublicKey k, validatePrivateKey h.h s c]
  exact ⟨neverFails _ _ _, neverFails _ _ _, neverFails _ _ _, by simp, by simp⟩

end MLKEM.Equivalence
