import MLKEM.Models.Functional.MLKEM
import MLKEM.Equivalence.Statements.Hashes

/-! Private-key validation compares the stored digest with SHA3-256 of
the embedded public key. The ciphertext is used only for its static type. -/

namespace MLKEM.Equivalence.Libcrux
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP

private theorem eqBytes (a b : List UInt8) :
    Externals.equal core.cmp.PartialEqU8 (a.map byte) (b.map byte) = .ok (a == b) := by
  by_cases len : a.length = b.length
  · simp only [Externals.equal, List.length_map, len, if_true]
    clear len
    induction a generalizing b with
    | nil => cases b <;> rfl
    | cons x xs ih =>
      cases b with
      | nil => rfl
      | cons y ys =>
        have inj : byte x = byte y ↔ x = y :=
          ⟨fun h => congrArg (fun c : U8 => UInt8.ofBitVec c.bv) h, congrArg byte⟩
        simp only [List.map_cons, Externals.equal.go, bind_ok, List.cons_beq_cons]
        by_cases h : x = y
        · subst y
          simpa using ih ys
        · simp [inj, h]
  · have ne : a ≠ b := fun h => len (congrArg List.length h)
    rw [Externals.equal_of_length_ne _ (by simpa only [List.length_map] using len)]
    simp [ne]

private theorem middle (before xs after : List UInt8) (i j : Nat)
    (hi : i = before.length) (hj : j = i + xs.length) :
    ((before ++ (xs ++ after)).map byte).slice i j = xs.map byte := by
  subst j i
  simp only [List.slice, Nat.add_sub_cancel_left, ← List.map_drop, List.drop_left,
    ← List.map_take, List.take_left]

variable [Keccak]

theorem hashWrapper (agree : Hash256Agreement) (src : Equivalence.Statements.ByteSlice) :
    Models.Libcrux.hash_functions.portable.H src = .ok (packSeed (Keccak.sha3_256 (readBytes src))) := by
  let buf := Aeneas.Std.Array.repeat 32#usize 0#u8
  have hlen : buf.to_slice.val.length = 32 := by
    change buf.val.length = 32
    rw [buf.property]
    scalar_tac
  obtain ⟨out, heq, hbytes⟩ := agree buf.to_slice src hlen
  have hl : out.val.length = (32#usize).val := by
    rw [hbytes, List.length_map, Vector.length_toList]
    scalar_tac
  simp only [hash_functions.portable.H, lift, Array.to_slice_mut, bind_ok]
  change Aeneas.Std.bind (libcrux_sha3.portable.sha256 buf.to_slice src) (fun s => Result.ok (buf.from_slice s)) = _
  rw [heq, bind_ok]
  apply congrArg Result.ok
  apply Aeneas.Std.Array.ext
  rw [Array.from_slice_val _ _ hl, hbytes, packSeed, pack, Array.from_val]

private theorem validateDkSpec {k n : Usize} (hk : k.val ≤ 4) (hn : n.val = 768 * k.val + 96)
    (sk : types.MlKemPrivateKey n) (s pk : List UInt8) (digest z : Seed)
    (hs : s.length = 384 * k.val) (hp : pk.length = 384 * k.val + 32)
    (layout : sk.value.val = (s ++ pk ++ digest.toList ++ z.toList).map byte)
    (agree : Hash256Agreement) :
    ind_cca.validate_private_key_only
      (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash k) sk
      ⦃ b => b = (Keccak.sha3_256 pk == digest) ⦄ := by
  unfold ind_cca.validate_private_key_only
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step as ⟨stop, hstop⟩
  step as ⟨src, hsrc, _⟩
  have input : readBytes src = pk := by
    rw [Array.val_to_slice] at hsrc
    rw [layout, List.append_assoc, List.append_assoc, middle s pk _ _ _ (by omega) (by omega)] at hsrc
    unfold readBytes
    rw [hsrc, List.map_map]
    exact List.map_id pk
  have hashed := hashWrapper agree src
  rw [input] at hashed
  have digestEq : hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.H k src =
      .ok (packSeed (Keccak.sha3_256 pk)) := hashed
  rw [digestEq, bind_ok]
  step as ⟨start, hstart⟩
  step as ⟨last, hlast⟩
  step as ⟨expected, hexpected, _⟩
  rw [Array.val_to_slice] at hexpected
  rw [layout, List.append_assoc, middle (s ++ pk) digest.toList z.toList _ _
    (by rw [List.length_append]; omega) (by rw [Vector.length_toList]; omega)] at hexpected
  simp only [Array.Insts.CoreCmpPartialEqShared0Slice.eq, packSeed, pack, Array.from_val]
  rw [hexpected, eqBytes, spec_ok]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, Vector.toList_inj]

/-- The extra ciphertext does not affect the Rust hash check. This covers
every serialized secret key, including an incorrect embedded hash. -/
theorem validatePrivateKey [p : Params] (agree : Hash256Agreement)
    (sk : SecretKey) (ct : Ciphertext) :
    (portable p).checkDk ((portable p).packDk sk) ((portable p).packCt ct) =
      .ok (Models.Functional.validatePrivateKey sk) := by
  let k : Usize := match p.variant with
    | .mlkem512 => 2#usize
    | .mlkem768 => 3#usize
    | .mlkem1024 => 4#usize
  have rank : k.val = kvec := by
    rcases p with ⟨_ | _ | _⟩ <;> simp [k, kvec]
  have hk : k.val ≤ 4 := by
    rw [rank]
    unfold kvec
    split <;> decide
  have hn : (portable p).dkSize.val = 768 * k.val + 96 := by
    rw [← (portable p).dkLength, rank]
    omega
  have callEq : (portable p).checkDk ((portable p).packDk sk) ((portable p).packCt ct) =
      ind_cca.validate_private_key_only
        (hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash k)
        ((portable p).packDk sk) := by
    rcases p with ⟨_ | _ | _⟩ <;> rfl
  rw [callEq]
  obtain ⟨s, pk, digest, z⟩ := sk
  have resultSpec := validateDkSpec hk hn ((portable p).packDk (s, pk, digest, z))
    s.toList (pk.1.toList ++ pk.2.toList) digest z (by simp [rank])
    (by simp [rank]) (by simp only [Portable.packDk, pack, publicBytes, Array.from_val, Vector.toList_append]) agree
  obtain ⟨out, eq, ret⟩ := spec_imp_exists resultSpec
  rw [eq, ret]
  rfl

end MLKEM.Equivalence.Libcrux
