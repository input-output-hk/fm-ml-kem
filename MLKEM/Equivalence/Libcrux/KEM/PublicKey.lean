import MLKEM.Equivalence.Libcrux.Codecs.Keys.Encode
import MLKEM.Models.Functional.MLKEM

/-! Combine deserialization, reduction, serialization and array comparison
to prove the public-key check. The common seed cancels from the comparison. -/

namespace MLKEM.Equivalence.Libcrux
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Packing
open MLKEM.Equivalence.Libcrux.Portable

private theorem eqList (xs ys : List UInt8) (hl : xs.length = ys.length) :
    List.allM (fun (x,y) => do
      let b ← core.cmp.PartialEqU8.ne x y
      Result.ok (decide (¬ b = true))) ((xs.map byte).zip (ys.map byte)) = .ok (xs == ys) := by
  induction xs generalizing ys with
  | nil =>
    cases ys <;> simp_all
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hl
    | cons y ys =>
      have inj : byte x = byte y ↔ x = y :=
        ⟨fun h => congrArg (fun c : U8 => UInt8.ofBitVec c.bv) h, congrArg byte⟩
      simp only [List.map_cons, List.zip_cons_cons, List.allM_cons, List.cons_beq_cons]
      have recEq := ih ys (by simpa using hl)
      by_cases h : x = y
      · subst y
        simpa [liftFun2, core.cmp.impls.PartialEqU8.ne] using recEq
      · have diff : (x == y) = false := by simp [beq_eq_false_iff_ne, h]
        simp [liftFun2, core.cmp.impls.PartialEqU8.ne, inj, h, diff]
        rfl

private theorem eqArray {n : Usize} (a b : Aeneas.Std.Array U8 n) (xs ys : List UInt8)
    (hx : a.val = xs.map byte) (hy : b.val = ys.map byte) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b = .ok (xs == ys) := by
  have hl : a.val.length = b.val.length := a.property.trans b.property.symm
  unfold core.array.equality.PartialEqArray.eq
  rw [if_pos hl, hx, hy]
  exact eqList xs ys (by simpa [hx, hy] using hl)

variable [p : Params]

theorem Portable.validateEkSpec {k n : Usize} (hk : k.val = kvec) (hn : n.val = 384*kvec + 32)
    (key : Aeneas.Std.Array U8 n) (b : PKVec) (seed : Seed)
    (layout : key.val = (b.toList ++ seed.toList).map byte) :
    ind_cca.validate_public_key k ops key ⦃ r => r = checkEk (b,seed) ⦄ := by
  unfold ind_cca.validate_public_key
  step with ranked k (by rw [hk]; exact rank) as ⟨len, hlen⟩
  rw [hk] at hlen
  step as ⟨s,hs,ls⟩
  have endIdx : len.val = b.toList.length := by simpa using hlen
  change s.val = key.val.slice 0 len.val at hs
  simp only [List.slice, List.drop_zero, Nat.sub_zero] at hs
  have h : s.val = b.toList.map byte := by
    rw [hs, layout, endIdx, ← List.map_take, List.take_left]
  have hr : Reads b 0 s := by
    intro i hi
    have hi' : i < 384*kvec := by simpa [h] using hi
    rw [h, getElem!_pos (b.toList.map byte) i (by simpa using hi'),
      List.getElem_map, Vector.getElem_toList, Nat.zero_add,
      input, Packing.getD _ _ hi']
    rfl
  step with readKey b k hk s (by simp [h]) hr as ⟨v,hv⟩
  step as ⟨z,hz,lz⟩
  have hz' : z.val = seed.toList.map byte := by
    change z.val = key.val.drop len.val at hz
    rw [hz, layout, endIdx, ← List.map_drop, List.drop_left]
  step with writeKey b k n hk hn v hv z (by simp [hz']) as ⟨a,ha⟩
  rw [hz', ← List.map_append] at ha
  rw [eqArray key a _ _ layout ha, spec_ok]
  apply Bool.eq_iff_iff.mpr
  rw [checkEk, beq_iff_eq, beq_iff_eq, List.append_left_inj, Vector.toList_inj]
  exact eq_comm

/-- The portable Rust modulus check succeeds and returns the pure validator's
answer for every correctly sized byte string, including noncanonical encodings. -/
theorem validatePublicKey (pk : PublicKey) :
    (portable p).checkEk ((portable p).packEk pk) = .ok (Models.Functional.validatePublicKey pk) := by
  let k : Usize := match p.variant with
    | .mlkem512 => 2#usize
    | .mlkem768 => 3#usize
    | .mlkem1024 => 4#usize
  have hk : k.val = kvec := by
    rcases p with ⟨_ | _ | _⟩ <;> simp [k, kvec]
  have callEq : (portable p).checkEk ((portable p).packEk pk) =
      ind_cca.validate_public_key k ops ((portable p).packEk pk).value := by
    rcases p with ⟨_ | _ | _⟩ <;> rfl
  rw [callEq]
  obtain ⟨out, eq, ret⟩ := spec_imp_exists (validateEkSpec hk (portable p).ekLength.symm
    ((portable p).packEk pk).value pk.1 pk.2
    (by simp only [Equivalence.Statements.Portable.packEk, pack, publicBytes, Vector.toList_append]))
  rw [eq, ret]

end MLKEM.Equivalence.Libcrux
