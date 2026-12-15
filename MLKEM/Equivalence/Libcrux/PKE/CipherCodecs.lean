import MLKEM.Equivalence.Libcrux.PKE.CipherNoise
import MLKEM.Equivalence.Libcrux.Codecs.Message.Message

/-! Byte-level contracts at the boundary of the verified arithmetic. -/

namespace MLKEM.Equivalence.Libcrux.Cipher
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Matrix (K rankEq atIdx Mat)
open Product (Vec)
open Encryption (sizes)
open KeyGeneration (hasher config emptyRings)
variable [p : Params]

theorem lengthU : sizes.c1.val = 32*du*kvec := by rcases p with ⟨_ | _ | _⟩ <;> rfl
theorem lengthV : sizes.c2.val = 32*dv := by rcases p with ⟨_ | _ | _⟩ <;> rfl

structure Writers : Prop where
  writeU : ∀ (u : PolyVec) (x : Vec) (s : Slice U8),
    Noise.VecRep (Binomial.Centered 1664) u x → s.val.length = 32*du*kvec →
    ∃ t, ind_cpa.compress_then_serialize_u sizes.c1 sizes.u sizes.block ops x s = .ok t ∧
      t.val = (encodeU u).toList.map byte
  writeV : ∀ (v : Poly) (x : RE) (s : Slice U8),
    Binomial.Centered 1664 v x → s.val.length = 32*dv →
    ∃ t, serialize.compress_then_serialize_ring_element_v K sizes.v sizes.c2 ops x s = .ok t ∧
      t.val = (encodeV v).toList.map byte

structure Readers : Prop where
  readU : ∀ ct : Ciphertext, ∃ x,
    ind_cpa.deserialize_then_decompress_u K sizes.u ops ((portable p).packCt ct).value = .ok x ∧
    Noise.VecRep (Binomial.Centered 1664) (nttv (decodeU ct.1)) x
  readV : ∀ (v : CtPoly) (s : Slice U8), s.val = v.toList.map byte → ∃ y,
    serialize.deserialize_then_decompress_ring_element_v K sizes.v ops s = .ok y ∧
    Binomial.Centered 3328 (decodeV v) y

theorem suffix (ct : Ciphertext) : ∃ s,
    core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) ((portable p).packCt ct).value
      { start := sizes.c1 } = .ok s ∧ s.val = ct.2.toList.map byte := by
  have sp : core.array.Array.index (core.ops.index.IndexSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) ((portable p).packCt ct).value
      { start := sizes.c1 } ⦃ r => r.val = ct.2.toList.map byte ⦄ := by
    have le := lengthU
    have len := (portable p).ctLength
    step as ⟨s,hs⟩
    rw [hs]
    simp [Equivalence.Statements.Portable.packCt, pack, le]
  exact spec_imp_exists sp

theorem decrypt (r : Readers) : Decapsulation.UnpackedSpec := by
  intro b a ct ha
  obtain ⟨x, ex, hx⟩ := r.readU ct
  obtain ⟨s, es, hs⟩ := suffix ct
  obtain ⟨y, ey, hy⟩ := r.readV ct.2 s hs
  obtain ⟨m, em, hm⟩ := spec_imp_exists (recover b ha hx hy)
  obtain ⟨clean, eq⟩ := KeyGeneration.wipePoly m
  change polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize.zeroize ops m = .ok clean at eq
  unfold ind_cpa.decrypt_unpacked
  simp only [ex, es, ey, em, Message.write _ m hm, eq, bind_tc_ok]
  rfl

variable [Keccak]

noncomputable abbrev c1 := ind_cpa.encrypt_c1 sizes.c1 sizes.u sizes.block (config p).eta
  (config p).randomSize 2#usize 128#usize ops (hasher K)

theorem firstPart (w : Writers) (h : HashAgreement) (coins : Seed) (a : Mat K) (m : PolyMat)
    (ha : Matrix.Represents m a) (s : Slice U8) (hs : s.val.length = 32*du*kvec) :
    let r := nttv (noiseVec eta1 coins 0)
    let e := noiseVec eta2 coins kvec
    ∃ x z t, c1 (packSeed coins).to_slice a s = .ok ((x,z),t) ∧
      Noise.VecRep (Binomial.Centered 1664) r x ∧
      Binomial.Centered 2 (noise eta2 coins (2*kvec)) z ∧
      t.val = (encodeU (vecAdd (invnttv (nttMmul m r)) e)).toList.map byte := by
  have init : core.array.from_fn K
      (ind_cpa.encrypt_c1.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement
        sizes.c1 sizes.u sizes.block (config p).eta (config p).randomSize 2#usize 128#usize ops
        (hasher K)) () = .ok emptyRings := KeyGeneration.initError
  have init' : core.array.from_fn K
      (ind_cpa.encrypt_c1.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement
        sizes.c1 sizes.u sizes.block (config p).eta (config p).randomSize 2#usize 128#usize ops
        (hasher K)) () = .ok emptyRings := KeyGeneration.initError
  obtain ⟨x, ex, hx⟩ := Noise.vector Binomial.cbd Transform.forward h coins 0 (.inl rfl)
  rw [Nat.zero_add, show byte (0 : Nat).toUInt8 = 0#u8 by rfl] at ex
  obtain ⟨e, ee, he⟩ := errors h coins
  obtain ⟨b, dst, z, eb, ed, ez, hz⟩ := lastError h coins
  obtain ⟨u, eu, hu⟩ := spec_imp_exists (first m a _ _ x e ha hx he)
  obtain ⟨t, et, ht⟩ := w.writeU _ u s hu hs
  obtain ⟨_, hb, _⟩ := spec_imp_exists (KeyGeneration.wipe b)
  obtain ⟨_, hd, _⟩ := spec_imp_exists (KeyGeneration.wipe dst)
  obtain ⟨_, we⟩ := KeyGeneration.wipeArray _ KeyGeneration.wipePoly e
  obtain ⟨_, wu⟩ := KeyGeneration.wipeArray _ KeyGeneration.wipePoly u
  refine ⟨x,z,t,?_,hx,hz,ht⟩
  unfold c1 ind_cpa.encrypt_c1
  rw [KeyGeneration.padNoise, bind_tc_ok, init, bind_tc_ok, ex, bind_tc_ok]
  conv => lhs; whnf
  rw [init']
  simp only [ee, bind_tc_ok]
  conv => lhs; whnf
  rw [eb]
  change hash_functions.portable.PortableHash.Insts.Libcrux_ml_kemHash_functionsHash.PRF K 128#usize b.to_slice = .ok dst at ed
  simp only [lift, bind_tc_ok, ed, ez, eu, et, hb, we, hd, wu]

omit [Keccak] in
theorem secondPart (w : Writers) (m : Seed) {t r : PolyVec} {a x : Vec} {e : Poly} {z : RE}
    (ht : Noise.VecRep Matrix.Rep t a) (hr : Noise.VecRep (Binomial.Centered 1664) r x)
    (he : Binomial.Centered 2 e z) (s : Slice U8) (hs : s.val.length = 32*dv) :
    ∃ out, ind_cpa.encrypt_c2 sizes.v sizes.c2 ops a x z (packSeed m) s = .ok out ∧
      out.val = (encodeV (polyAdd (polyAdd (invntt (nttDotp t r)) e) (decode1 m))).toList.map byte := by
  obtain ⟨y,ey,hy⟩ := Message.read m
  obtain ⟨v,ev,hv⟩ := spec_imp_exists (second ht hr he hy)
  obtain ⟨out,eq,ho⟩ := w.writeV _ v s hv hs
  obtain ⟨a',wa⟩ := KeyGeneration.wipePoly y
  obtain ⟨b',wb⟩ := KeyGeneration.wipePoly v
  change polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize.zeroize ops y = .ok a' at wa
  change polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize.zeroize ops v = .ok b' at wb
  refine ⟨out,?_,ho⟩
  unfold ind_cpa.encrypt_c2
  rw [ey, bind_tc_ok, ev, bind_tc_ok, eq, bind_tc_ok, wa, bind_tc_ok, wb, bind_tc_ok]

theorem encrypt (w : Writers) : Encryption.CoreSpec := by
  rintro h b m y msg coins ⟨ht,ha⟩
  have lu := lengthU
  have lv := lengthV
  have len := (portable p).ctLength
  suffices Encryption.coreEncrypt y (packSeed msg) (packSeed coins).to_slice
      ⦃ r => r = ((portable p).packCt (Encryption.body b m msg coins)).value ⦄ by
    obtain ⟨_,eq,rfl⟩ := spec_imp_exists this
    exact eq
  unfold Encryption.coreEncrypt ind_cpa.encrypt_unpacked
  step as ⟨s,back,hs,ls,hback⟩
  obtain ⟨x,z,t,eq,hx,hz,et⟩ := firstPart w h coins y.A m ha s (by scalar_tac)
  unfold c1 at eq
  rw [eq, bind_tc_ok]
  step as ⟨s',back',hs',ls',hback'⟩
  obtain ⟨v,ev,hv⟩ := secondPart w msg ht hx hz s' (by scalar_tac)
  obtain ⟨_,wx⟩ := KeyGeneration.wipeArray _ KeyGeneration.wipePoly x
  obtain ⟨clean,wz⟩ := KeyGeneration.wipePoly z
  change polynomial.PolynomialRingElement.Insts.Libcrux_secretsZeroizationZeroize.zeroize ops z = .ok clean at wz
  simp only [ev, wx, wz, bind_tc_ok, spec_ok]
  apply Subtype.ext
  have tl : t.val.length = sizes.c1.val := by rw [et, List.length_map, Vector.length_toList, lu]
  have vl : v.val.length = sizes.c2.val := by rw [hv, List.length_map, Vector.length_toList, lv]
  have tprefix := KeyGeneration.appendField (Array.repeat (portable p).ctSize 0#u8).val
    t.val 0 (by scalar_tac)
  rw [Nat.zero_add, tl, List.take_zero, List.nil_append, ← hback] at tprefix
  have full := KeyGeneration.appendField (back t).val v.val sizes.c1.val (by scalar_tac)
  rw [List.take_of_length_le (by rw [List.length_setSlice!]; scalar_tac), tprefix] at full
  rw [hback',full,et,hv]
  simp [Equivalence.Statements.Portable.packCt, pack, Encryption.body]

omit p [Keccak] in
theorem sufficesForAll (w : ∀ [Params], Writers) (r : ∀ [Params], Readers) : AllVariants :=
  Product.sufficesForAll (fun {_ _} => encrypt w) (fun {_} => decrypt r)

end MLKEM.Equivalence.Libcrux.Cipher
