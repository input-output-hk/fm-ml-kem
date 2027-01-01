import MLKEM.Equivalence.Libcrux.Codecs.Ciphertext.Block4
import MLKEM.Equivalence.Libcrux.Codecs.Ciphertext.Block10
import MLKEM.Equivalence.Libcrux.Codecs.Decompress
import MLKEM.Equivalence.Libcrux.NTT.Forward.FirstLayer

/-! Each block consumes twice the bit width in bytes and produces
sixteen consecutive coefficients. -/

namespace MLKEM.Equivalence.Libcrux.Layout
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing

def decoded (w : Nat) (f : Nat → Nat) : Poly :=
  Vector.ofFn fun i => Models.Gaudi.decompress w (bits 8 w (w*i.val) f)

def ReadPoly (w : Nat) (fn : Slice U8 → Result RE) :=
  ∀ (s : Slice U8) (f : Nat → Nat), s.val.length = 32*w → ChunkReads f 0 s →
    fn s ⦃ r => Binomial.Centered 3328 (decoded w f) r ⦄

def store (staged : Bool) (d : I32) (a : RE) (i : Usize) (v : PV) (r : Enum Chunks) :
    Result (EnumFlow Chunks RE) := do
  if staged then
    let x ← Array.update a.coefficients i v
    let y ← Array.index_usize x i
    let t ← ops.decompress_ciphertext_coefficient d y
    let b ← Array.update x i t
    .ok (.cont (r, ⟨b⟩))
  else
    let t ← ops.decompress_ciphertext_coefficient d v
    let b ← Array.update a.coefficients i t
    .ok (.cont (r, ⟨b⟩))

theorem direct (staged : Bool) (d : I32) (a : RE) (i : Usize) (hi : i.val < 16)
    (v : PV) (r : Enum Chunks) : store staged d a i v r = store false d a i v r := by
  cases staged
  · rfl
  have same (t : PV) : (a.coefficients.set i v).set i t = a.coefficients.set i t := by
    apply Aeneas.Std.Array.ext
    simp [Array.set_val_eq]
  simp only [store, if_true, Bool.false_eq_true, if_false, Matrix.updateAt (k := 16#usize) (α := PV) _ i hi,
    Matrix.readAt (k := 16#usize) (α := PV) _ i hi, Matrix.atSet, bind_ok, same]

def consume (staged : Bool) (d : I32) (fn : Slice U8 → Result PV) (i : Usize) (s : Slice U8)
    (r : Enum Chunks) (a : RE) : Result (EnumFlow Chunks RE) := do
  let v ← fn s
  store staged d a i v r

theorem consumeLoop (staged : Bool) {w : Nat} {fn : Slice U8 → Result PV} (read : Read w fn)
    (hw : w ≤ 11) (d : I32) (hd : d.val = w) (a : Usize) (ha : a.val = 2*w)
    (pos : 0 < a.val) (s : Slice U8) (f : Nat → Nat) (hs : s.val.length = 32*w)
    (hr : ChunkReads f 0 s) (u : Chunks) (hu : remaining s a pos 0 u) :
    loop (each chunksIt (consume staged d fn)) (⟨u,0#usize⟩,zeroRE)
      ⦃ r => Binomial.Centered 3328 (decoded w f) r ⦄ := by
  let inv := fun k (x : RE) => ∀ j (hj : j < 16), j < k →
    Transform.Block 3328 (Transform.values (decoded w f) j) (Transform.row x j hj)
  apply spec_mono (chunksBy f 0 16 (by decide) s a pos (by omega) hr u hu inv zeroRE
    (by intro j hj h;omega) (consume staged d fn) ?_)
  · intro y h j hj _
    exact h j hj hj
  intro i t r x hi len bytes H
  let b := fun k => f (a.val*i.val+k)
  have readAt (k : Nat) (hk : k < t.val.length) : t.val[k]! = octet (b k) := by
    have e : t.val[k]!.val = b k := by simpa [b] using bytes k hk
    rw [UScalar.eq_equiv, ← e]
    change _ = (BitVec.ofNat 8 t.val[k]!.val).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by scalar_tac)]
  unfold consume
  step with read t b (by omega) readAt as ⟨v,hv⟩
  rw [direct staged d x i hi]
  unfold store
  simp only [Bool.false_eq_true, if_false]
  step with Quantize.decompressBlock w hw d hd _ (fun j _ => bound _ _ _ _) hv as ⟨z,hz⟩
  step as ⟨y,hy⟩
  subst y
  refine ⟨_,rfl,?_⟩
  intro j hj hj'
  simp only [Transform.row, Matrix.atSet]
  by_cases e : j = i.val
  · subst j
    rw [if_pos rfl]
    intro k hk
    dsimp only [Transform.values]
    rw [Packing.getD _ _ (by omega),decoded,Vector.getElem_ofFn]
    dsimp only
    rw [show w*(i.val*16+k) = 8*(a.val*i.val)+w*k by rw [ha]; ring,
      offset _ (by decide)]
    exact hz k hk
  · rw [if_neg e]
    exact H j hj (by omega)

def runRead (staged : Bool) (a : Usize) (d : I32) (fn : Slice U8 → Result PV) (s : Slice U8) :
    Result RE := do
  let init ← polynomial.PolynomialRingElement.ZERO ops
  let ce ← core.slice.Slice.chunks_exact s a
  let iter ← core.iter.traits.iterator.Iterator.enumerate.trait_default chunksIt ce
  loop (each chunksIt (consume staged d fn)) (iter,init)

theorem readPoly (staged : Bool) {w : Nat} {fn : Slice U8 → Result PV} (read : Read w fn)
    (hw : w ≤ 11) (d : I32) (hd : d.val = w) (a : Usize) (ha : a.val = 2*w)
    (pos : 0 < a.val) : ReadPoly w (runRead staged a d fn) := by
  intro s f hs hr
  unfold runRead
  rw [Portable.zero, bind_ok]
  step with makeChunks s a pos as ⟨u,hu⟩
  simp only [core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  exact consumeLoop staged read hw d hd a ha pos s f hs hr u hu

theorem decode4 : ReadPoly 4 (serialize.deserialize_then_decompress_4 ops) := by
  have eq : serialize.deserialize_then_decompress_4 ops =
      runRead false 8#usize 4#i32 ops.deserialize_4 := by
    have e : (fun (u,x) => serialize.deserialize_then_decompress_4_loop.body ops u x) =
        each chunksIt (consume false 4#i32 ops.deserialize_4) := by
      funext ⟨u,x⟩
      unfold serialize.deserialize_then_decompress_4_loop.body each
      dsimp only
      congr 1
      funext ⟨o,r⟩
      rcases o with _ | ⟨j,t⟩ <;> rfl
    funext s
    unfold serialize.deserialize_then_decompress_4 serialize.deserialize_then_decompress_4_loop
    rw [e]
    rfl
  rw [eq]
  exact readPoly false readBlock4 (by decide) _ rfl _ rfl (by decide)

theorem decode5 : ReadPoly 5 (serialize.deserialize_then_decompress_5 ops) := by
  have eq : serialize.deserialize_then_decompress_5 ops =
      runRead true 10#usize 5#i32 ops.deserialize_5 := by
    have e : (fun (u,x) => serialize.deserialize_then_decompress_5_loop.body ops u x) =
        each chunksIt (consume true 5#i32 ops.deserialize_5) := by
      funext ⟨u,x⟩
      unfold serialize.deserialize_then_decompress_5_loop.body each
      dsimp only
      congr 1
      funext ⟨o,r⟩
      rcases o with _ | ⟨j,t⟩ <;> rfl
    funext s
    unfold serialize.deserialize_then_decompress_5 serialize.deserialize_then_decompress_5_loop
    rw [e]
    rfl
  rw [eq]
  exact readPoly true readBlock5 (by decide) _ rfl _ rfl (by decide)

theorem decode10 : ReadPoly 10 (serialize.deserialize_then_decompress_10 ops) := by
  have eq : serialize.deserialize_then_decompress_10 ops =
      runRead false 20#usize 10#i32 ops.deserialize_10 := by
    have e : (fun (u,x) => serialize.deserialize_then_decompress_10_loop.body ops u x) =
        each chunksIt (consume false 10#i32 ops.deserialize_10) := by
      funext ⟨u,x⟩
      unfold serialize.deserialize_then_decompress_10_loop.body each
      dsimp only
      congr 1
      funext ⟨o,r⟩
      rcases o with _ | ⟨j,t⟩ <;> rfl
    funext s
    unfold serialize.deserialize_then_decompress_10 serialize.deserialize_then_decompress_10_loop
    rw [e]
    rfl
  rw [eq]
  exact readPoly false readBlock10 (by decide) _ rfl _ rfl (by decide)

theorem decode11 : ReadPoly 11 (serialize.deserialize_then_decompress_11 ops) := by
  have eq : serialize.deserialize_then_decompress_11 ops =
      runRead false 22#usize 11#i32 ops.deserialize_11 := by
    have e : (fun (u,x) => serialize.deserialize_then_decompress_11_loop.body ops u x) =
        each chunksIt (consume false 11#i32 ops.deserialize_11) := by
      funext ⟨u,x⟩
      unfold serialize.deserialize_then_decompress_11_loop.body each
      dsimp only
      congr 1
      funext ⟨o,r⟩
      rcases o with _ | ⟨j,t⟩ <;> rfl
    funext s
    unfold serialize.deserialize_then_decompress_11 serialize.deserialize_then_decompress_11_loop
    rw [e]
    rfl
  rw [eq]
  exact readPoly false readBlock11 (by decide) _ rfl _ rfl (by decide)

end MLKEM.Equivalence.Libcrux.Layout
