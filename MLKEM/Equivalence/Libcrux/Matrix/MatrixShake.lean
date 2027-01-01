import MLKEM.Equivalence.Libcrux.Matrix.MatrixBatch
import MLKEM.Equivalence.Libcrux.KeyGen.KeyGeneration

/-! Relate the portable SHAKE128 state array to independent pure streams.
The initial call squeezes three blocks and later calls squeeze one. -/

namespace MLKEM.Equivalence.Libcrux.Matrix
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

open Models.Libcrux.libcrux_sha3.portable Models.Libcrux.hash_functions.portable
open KeyGeneration (hasher)

abbrev KS := Models.Libcrux.libcrux_sha3.portable.KeccakState
abbrev States (k : Usize) := Fin k.val → State

def Valid (k : Usize) := k = 2#usize ∨ k = 3#usize ∨ k = 4#usize

theorem checkRank (k : Usize) (h : Valid k) :
    (if k = 2#usize then Result.ok () else
      massert ((decide (k = 3#usize) || decide (k = 4#usize)) = true)) = .ok () := by
  rcases h with rfl | rfl | rfl <;> rfl

variable {k size : Usize}

def Produced (rel : KS → State → Prop) (s : States k) (b : Fin k.val → List UInt8)
    (out : Batch k size × PortableHash k) :=
  ∀ i, rel (atIdx out.2.shake128_state i) (s i) ∧ (atIdx out.1 i).val = (b i).map byte

abbrev Pull := KS → Slice U8 → Result (KS × Slice U8)

def Squeeze (pull : Pull) (size : Usize) (rel : KS → State → Prop)
    (s : State) (b : List UInt8) (x : KS) :=
  ∀ dst : Slice U8, dst.val.length = size.val →
    ∃ y out, pull x dst = .ok (y, out) ∧ out.val = b.map byte ∧ out.val.length = size.val ∧ rel y s

theorem absorb (seeds : Batch k 34#usize) (hk : Valid k) (initial : KS)
    (init : incremental.shake128_init = .ok initial) (P : Fin k.val → KS → Prop)
    (ok : ∀ i, ∃ y, incremental.shake128_absorb_final initial (atIdx seeds i).to_slice = .ok y ∧ P i y) :
    (hasher k).shake128_init_absorb_final seeds
      ⦃ r => ∀ i, P i (atIdx r.shake128_state i) ⦄ := by
  change shake128_init_absorb_final seeds ⦃ r => ∀ i, P i (atIdx r.shake128_state i) ⦄
  unfold shake128_init_absorb_final
  rw [checkRank k hk, bind_ok, init, bind_ok]
  let inv := fun j (a : Arr KS k) =>
    Across j (fun i => atIdx a i = initial) (fun i => P i (atIdx a i))
  have sp : shake128_init_absorb_final_loop ⟨0#usize, k⟩ seeds (Array.repeat k initial)
      ⦃ a => ∀ i, P i (atIdx a i) ⦄ := by
    unfold shake128_init_absorb_final_loop
    apply forRange k _ inv _ _ (by intro i; simp [atRepeat])
    · intro r a _ _ hn h
      simp only [shake128_init_absorb_final_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, fun i => by simpa [i.isLt] using h i⟩
    · intro r r' a lt _ hn h
      let i : Fin k.val := ⟨r.start.val, lt⟩
      have eq : atIdx a i = initial := by simpa [i] using h i
      obtain ⟨y, ret, hy⟩ := ok i
      simp only [shake128_init_absorb_final_loop.body, hn, bind_ok, uncurry_apply_pair]
      step as ⟨x, back, hx, hb⟩
      step as ⟨seed, hs⟩
      step as ⟨src, ht⟩
      change x = atIdx a i at hx
      change seed = atIdx seeds i at hs
      rw [hx, eq, ht, hs, ret, bind_ok, spec_ok, hb]
      refine ⟨_, rfl, ?_⟩
      apply acrossNext (i := r.start) lt h
      · simpa only [atSet, if_true] using hy
      · intro j ne
        simp only [atSet, if_neg ne, and_self]
  step with sp as ⟨a, ha⟩
  exact ha

abbrev SqueezeState (k size : Usize) := PortableHash k × Batch k size

def pullBody (pull : Pull) (p : Range × SqueezeState k size) :
    Result (ControlFlow (Range × SqueezeState k size) (Batch k size × PortableHash k)) := do
  let (o, r) ← Next p.1
  match o with
  | none => .ok (.done (p.2.2, p.2.1))
  | some i =>
    let (x, back) ← Array.index_mut_usize p.2.1.shake128_state i
    let (a, back') ← Array.index_mut_usize p.2.2 i
    let (s, put) ← lift (Array.to_slice_mut a)
    let (y, t) ← pull x s
    .ok (.cont (r, ⟨back y⟩, back' (put t)))

theorem pullAll (pull : Pull) (rel : KS → State → Prop) (s : States k)
    (b : Fin k.val → List UInt8) (state : PortableHash k) (out : Batch k size)
    (start : ∀ i, Squeeze pull size rel (s i) (b i) (atIdx state.shake128_state i)) :
    loop (pullBody pull) (⟨0#usize, k⟩, state, out) ⦃ r => Produced rel s b r ⦄ := by
  let inv := fun j (a : SqueezeState k size) =>
    Across j (fun i => Squeeze pull size rel (s i) (b i) (atIdx a.1.shake128_state i))
      (fun i => rel (atIdx a.1.shake128_state i) (s i) ∧ (atIdx a.2 i).val = (b i).map byte)
  apply forRange k _ inv _ _ (by intro i; simpa using start i)
  · rintro r ⟨u, w⟩ _ _ hn h
    simp only [pullBody, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, fun i => by simpa [i.isLt] using h i⟩
  · rintro r r' ⟨u, w⟩ lt _ hn h
    let i : Fin k.val := ⟨r.start.val, lt⟩
    have cur : Squeeze pull size rel (s i) (b i) (atIdx u.shake128_state i) := by
      simpa [i] using h i
    simp only [pullBody, hn, bind_ok, uncurry_apply_pair]
    step as ⟨x, back, hx, hb⟩
    step as ⟨a, back', ha, hb'⟩
    step as ⟨src, put, hs, hput⟩
    obtain ⟨y, t, ret, bytes, len, hy⟩ := cur src (hs ▸ a.property)
    change x = atIdx u.shake128_state i at hx
    rw [hx, ret, bind_ok, hb, hb', hput, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    apply acrossNext (i := r.start) lt h
    · simp only [atSet, if_true, Array.from_slice_val _ _ len]
      exact ⟨hy, bytes⟩
    · intro j ne
      simp only [atSet, if_neg ne, and_self]

theorem three (hk : Valid k) (rel : KS → State → Prop) (s : States k)
    (b : Fin k.val → List UInt8) (state : PortableHash k)
    (start : ∀ i, Squeeze incremental.shake128_squeeze_first_three_blocks 504#usize rel
      (s i) (b i) (atIdx state.shake128_state i)) :
    (hasher k).shake128_squeeze_first_three_blocks state ⦃ r => Produced rel s b r ⦄ := by
  change shake128_squeeze_first_three_blocks state ⦃ r => Produced rel s b r ⦄
  unfold shake128_squeeze_first_three_blocks
  rw [checkRank k hk, bind_ok]
  exact pullAll incremental.shake128_squeeze_first_three_blocks rel s b state
    (Array.repeat k (Array.repeat 504#usize 0#u8)) start

theorem single (hk : Valid k) (rel : KS → State → Prop) (s : States k)
    (b : Fin k.val → List UInt8) (state : PortableHash k)
    (start : ∀ i, Squeeze incremental.shake128_squeeze_next_block 168#usize rel
      (s i) (b i) (atIdx state.shake128_state i)) :
    (hasher k).shake128_squeeze_next_block state ⦃ r => Produced rel s b r ⦄ := by
  change shake128_squeeze_next_block state ⦃ r => Produced rel s b r ⦄
  unfold shake128_squeeze_next_block
  rw [checkRank k hk, bind_ok]
  exact pullAll incremental.shake128_squeeze_next_block rel s b state
    (Array.repeat k (Array.repeat 168#usize 0#u8)) start

variable [Keccak]

def advance (s : State) := (Keccak.shake128Squeeze s).1
def block (s : State) := (Keccak.shake128Squeeze s).2
def afterThree (s : State) := advance (advance (advance s))
def outputThree (s : State) :=
  block s ++ block (advance s) ++ block (advance (advance s))
def takeThree (s : State) :=
  Models.Functional.accepted (block s) ++ Models.Functional.accepted (block (advance s)) ++
    Models.Functional.accepted (block (advance (advance s)))

def Linked (rel : KS → State → Prop) : Prop :=
  ∀ x s, rel x s → Squeeze incremental.shake128_squeeze_next_block 168#usize rel
    (advance s) (block s).toList x

theorem initialBatch (hashes : Shake128Agreement) (hk : Valid k)
    (seeds : Batch k 34#usize) (s : States k)
    (hs : ∀ i, s i = Keccak.shake128Absorb (readBytes (atIdx seeds i).to_slice)) :
    ∃ rel state rand next, Linked rel ∧
      (hasher k).shake128_init_absorb_final seeds = .ok state ∧
      (hasher k).shake128_squeeze_first_three_blocks state = .ok (rand, next) ∧
      Produced rel (fun i => afterThree (s i)) (fun i => (outputThree (s i)).toList)
        (rand, next) := by
  obtain ⟨init, rel, hi, first, more⟩ := hashes
  have link : Linked rel := by
    intro x u hu dst len
    obtain ⟨y, t, ret, bytes, hr⟩ := more x u dst hu (by simpa using len)
    exact ⟨y, t, ret, bytes, by rw [bytes, List.length_map, Vector.length_toList]; scalar_tac, hr⟩
  let P := fun i x => Squeeze incremental.shake128_squeeze_first_three_blocks 504#usize
    rel (afterThree (s i)) (outputThree (s i)).toList x
  have ready : ∀ i, ∃ y, incremental.shake128_absorb_final init (atIdx seeds i).to_slice =
      .ok y ∧ P i y := by
    intro i
    have le : (atIdx seeds i).to_slice.val.length = 34 := by scalar_tac
    let zero := Array.repeat 504#usize 0#u8
    obtain ⟨y, _, _, hy, _⟩ := first _ zero.to_slice le (by scalar_tac)
    refine ⟨y, hy, ?_⟩
    intro dst len
    obtain ⟨z, u, t, hz, ret, bytes, hr⟩ := first _ dst le (by simpa using len)
    rw [hy] at hz
    replace hz := Result.ok_injective hz
    cases hz
    rw [hs]
    exact ⟨u, t, ret, bytes, by rw [bytes, List.length_map, Vector.length_toList]; scalar_tac, hr⟩
  obtain ⟨state, eq, h⟩ := spec_imp_exists (absorb seeds hk init hi P ready)
  obtain ⟨⟨rand, next⟩, ret, hout⟩ := spec_imp_exists
    (three hk rel (fun i => afterThree (s i)) (fun i => (outputThree (s i)).toList) state h)
  exact ⟨rel, state, rand, next, link, eq, ret, hout⟩

theorem scanThree (s : State) : scan (outputThree s).toList (8*21) = takeThree s := by
  rw [outputThree, Vector.toList_append, Vector.toList_append]
  rw [show 8*21 = 56+56+56 by decide, scanAppend _ _ (56+56) 56 (by simp) (by simp),
    scanAppend _ _ 56 56 (by simp) (by simp), scanBlock, scanBlock, scanBlock]
  rfl

end MLKEM.Equivalence.Libcrux.Matrix
