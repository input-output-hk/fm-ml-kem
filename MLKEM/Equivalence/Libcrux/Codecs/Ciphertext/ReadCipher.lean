import MLKEM.Equivalence.Libcrux.Codecs.Ciphertext.ReadPoly
import MLKEM.Equivalence.Libcrux.PKE.CipherCodecs

/-! Rust iterates over complete vector chunks of the whole ciphertext.
The final polynomial forms a shorter tail and contributes no chunk. -/

namespace MLKEM.Equivalence.Libcrux.Layout
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing

open Matrix (K rankEq atIdx)
open Encryption (sizes)
variable [p : Params]

theorem width : sizes.u.val = du := by rcases p with ⟨_ | _ | _⟩ <;> rfl
theorem blockSize : sizes.block.val = 32*du := by rcases p with ⟨_ | _ | _⟩ <;> rfl
theorem widths : (du = 10 ∧ dv = 4) ∨ (du = 11 ∧ dv = 5) := by
  rcases p with ⟨_ | _ | _⟩ <;> decide +kernel

theorem dispatchV : ReadPoly dv (serialize.deserialize_then_decompress_ring_element_v K sizes.v ops) := by
  have v4 : UScalar.cast .U32 4#usize = 4#u32 := by scalar_tac
  have v5 : UScalar.cast .U32 5#usize = 5#u32 := by scalar_tac
  rcases p with ⟨_ | _ | _⟩ <;> intro s f len h <;>
    simp only [serialize.deserialize_then_decompress_ring_element_v,sizes,lift,bind_ok,v4,v5]
  · exact decode4 s f len h
  · exact decode4 s f len h
  · exact decode5 s f len h

theorem dispatchU : ReadPoly du (serialize.deserialize_then_decompress_ring_element_u sizes.u ops) := by
  have v10 : UScalar.cast .U32 10#usize = 10#u32 := by scalar_tac
  have v11 : UScalar.cast .U32 11#usize = 11#u32 := by scalar_tac
  rcases p with ⟨_ | _ | _⟩ <;> intro s f len h <;>
    simp only [serialize.deserialize_then_decompress_ring_element_u,sizes,lift,bind_ok,v10,v11]
  · exact decode10 s f len h
  · exact decode10 s f len h
  · exact decode11 s f len h

omit p in
def source {n : Nat} (b : Bytes n) (i : Nat) := (b.getD i 0).toNat

omit p in
theorem sourceReads {n : Nat} (b : Bytes n) (s : Slice U8) (hs : s.val = b.toList.map byte) :
    ChunkReads (source b) 0 s := by
  intro i hi
  have hi' : i < n := by simpa [hs] using hi
  rw [hs,getElem!_pos (b.toList.map byte) i (by simpa using hi'),List.getElem_map,
    Vector.getElem_toList,source,Nat.zero_add,Packing.getD _ _ hi']
  rfl

theorem readV (v : CtPoly) (s : Slice U8) (hs : s.val = v.toList.map byte) : ∃ y,
    serialize.deserialize_then_decompress_ring_element_v K sizes.v ops s = .ok y ∧
    Binomial.Centered 3328 (decodeV v) y := by
  have e : decodeV v = decoded dv (source v) := by
    apply Vector.ext
    intro i hi
    rw [decodeV, Vector.getElem_map, byteDecode, Vector.getElem_ofFn,decoded,Vector.getElem_ofFn]
    rfl
  rw [e]
  exact spec_imp_exists (dispatchV s _ (by simp [hs]) (sourceReads v s hs))

omit p in
theorem shortTail {w : Nat} (hw : 0 < w) (xs ys : List U8) (n : Nat)
    (len : xs.length = w*n) (lt : ys.length < w) :
    (List.toChunksExact w hw (xs ++ ys)).1 = (List.toChunksExact w hw xs).1 := by
  induction n generalizing xs with
  | zero =>
    simp only [Nat.mul_zero, List.length_eq_zero_iff] at len
    subst xs
    rw [List.nil_append,List.toChunksExact,dif_pos lt,List.toChunksExact,dif_pos (by simpa)]
  | succ n ih =>
    rw [Nat.mul_succ] at len
    have le : w ≤ xs.length := by omega
    rw [List.toChunksExact, dif_neg (by rw [List.length_append]; omega),
      List.take_append_of_le_length le,
      List.drop_append_of_le_length le]
    conv => rhs; rw [List.toChunksExact,dif_neg (by omega)]
    dsimp only
    rw [ih _ (by rw [List.length_drop]; omega)]

theorem decodeAt (u : CtVec) (i : Nat) (hi : i < kvec) :
    (decodeU u)[i] = decoded du (fun j => source u (32*du*i+j)) := by
  apply Vector.ext
  intro j hj
  simp only [decodeU,decodeVec,Vector.getElem_ofFn,
    Packing.getD _ _ (show 256*i+j < 256*kvec by omega), decoded, byteDecode]
  change Models.Gaudi.decompress du (bits 8 du (du*(256*i+j)) (source u)) = _
  rw [show du*(256*i+j) = 8*(32*du*i)+du*j by ring,offset _ (by decide)]

theorem chunksU (ct : Ciphertext) (w : Usize) (hw : 0 < w.val) (eq : w.val = 32*du)
    (u : Chunks) (h : remaining ((portable p).packCt ct).value.to_slice w hw 0 u) :
    remaining (Equivalence.Statements.pack ct.1 Cipher.lengthU.symm).to_slice w hw 0 u := by
  simp only [remaining,Nat.mul_zero,List.drop_zero,Equivalence.Statements.Portable.packCt,Equivalence.Statements.pack,
    Array.val_to_slice,Array.from_val,Vector.toList_append,List.map_append] at h ⊢
  rw [h]
  apply shortTail hw _ _ kvec
  · simp [eq]
  · have := widths
    simp only [List.length_map,Vector.length_toList]
    omega

def readOne (i : Usize) (s : Slice U8) (r : Enum Chunks) (v : Product.Vec) :
    Result (EnumFlow Chunks Product.Vec) := do
  let a ← serialize.deserialize_then_decompress_ring_element_u sizes.u ops s
  let b ← Array.update v i a
  let (t,back) ← Array.index_mut_usize b i
  let y ← ntt.ntt_vector_u sizes.u ops t
  .ok (.cont (r,back y))

theorem vectorLoop (ct : Ciphertext) (w : Usize) (hw : 0 < w.val) (eq : w.val = 32*du)
    (u : Chunks) (h : remaining ((portable p).packCt ct).value.to_slice w hw 0 u) :
    ind_cpa.deserialize_then_decompress_u_loop sizes.u ops ⟨u,0#usize⟩ KeyGeneration.emptyRings
      ⦃ r => Noise.VecRep (Binomial.Centered 1664) (nttv (decodeU ct.1)) r ⦄ := by
  have body : (fun (t,x) => ind_cpa.deserialize_then_decompress_u_loop.body sizes.u ops t x) =
      each chunksIt readOne := by
    funext ⟨t,x⟩
    unfold ind_cpa.deserialize_then_decompress_u_loop.body each
    dsimp only
    congr 1
    funext ⟨o,r⟩
    rcases o with _ | ⟨j,s⟩ <;> rfl
  let s := (Equivalence.Statements.pack ct.1 Cipher.lengthU.symm).to_slice
  have len : s.val.length = w.val*K.val := by
    rw [eq,Matrix.rankEq]
    simp [s,Equivalence.Statements.pack,Array.to_slice]
  let inv := fun n (v : Product.Vec) => ∀ j : Fin K.val, j.val < n →
    Binomial.Centered 1664 ((nttv (decodeU ct.1))[j.val]'(by rw [← rankEq]; exact j.isLt))
      (atIdx v j)
  unfold ind_cpa.deserialize_then_decompress_u_loop
  rw [body]
  apply spec_mono (chunksBy (source ct.1) 0 K.val (by rw [rankEq]; exact rank.trans (by decide))
    s w hw len (sourceReads _ _ (by simp [s, Equivalence.Statements.pack])) u (chunksU ct w hw eq u h) inv KeyGeneration.emptyRings
    (by intro j hj;omega) readOne ?_)
  · intro y hy j
    exact hy j j.isLt
  intro i t r x hi sz ht hx
  have lt : i.val < kvec := by rwa [← rankEq]
  rw [Nat.zero_add,eq] at ht
  have read := dispatchU t (fun j => source ct.1 (32*du*i.val+j)) (sz.trans eq)
    (by intro j hj; rw [Nat.zero_add]; exact ht _ hj)
  unfold readOne
  step with read as ⟨a,ha⟩
  simp only [Matrix.updateAt x i hi, Matrix.mutAt (x.set i a) i hi, bind_ok,
    Matrix.atSet,if_true]
  step with Transform.vectorU sizes.u _ a ha as ⟨v,hv⟩
  refine ⟨_,rfl,?_⟩
  intro j hj
  by_cases same : j.val = i.val
  · have e : j = ⟨i.val,hi⟩ := Fin.ext same
    subst j
    simp only [nttv,Vector.getElem_map,Matrix.atSet,if_true,decodeAt _ _ lt]
    exact hv
  · simp only [Matrix.atSet,if_neg same]
    exact hx j (by omega)

theorem readU (ct : Ciphertext) : ∃ x,
    ind_cpa.deserialize_then_decompress_u K sizes.u ops ((portable p).packCt ct).value = .ok x ∧
    Noise.VecRep (Binomial.Centered 1664) (nttv (decodeU ct.1)) x := by
  have init : core.array.from_fn K
      (ind_cpa.deserialize_then_decompress_u.closure.Insts.CoreOpsFunctionFnMutTupleUsizePolynomialRingElement
        K (portable p).ctSize sizes.u ops) () = .ok KeyGeneration.emptyRings := KeyGeneration.initError
  apply spec_imp_exists
  unfold ind_cpa.deserialize_then_decompress_u constants.COEFFICIENTS_IN_RING_ELEMENT
  rw [init,bind_ok]
  simp only [lift,bind_ok]
  have hw := width
  have widths' := widths
  have upper : sizes.u.val ≤ 11 := by omega
  step as ⟨a,ha⟩
  step as ⟨w,he⟩
  have pos : 0 < w.val := by omega
  step with makeChunks _ w pos as ⟨u,hu⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  exact vectorLoop ct w pos (by omega) u hu

theorem readers : Cipher.Readers := ⟨readU, readV⟩

theorem decrypt : Decapsulation.DecryptSpec :=
  Decapsulation.fromUnpacked (Cipher.decrypt readers)

end MLKEM.Equivalence.Libcrux.Layout
