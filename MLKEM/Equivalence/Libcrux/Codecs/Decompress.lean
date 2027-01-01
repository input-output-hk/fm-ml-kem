import MLKEM.Equivalence.Libcrux.Codecs.Quantize

/-! Decompression rounds the doubled product by adding a power of two
before a signed right shift. All intermediate values fit in 32 bits. -/

namespace MLKEM.Equivalence.Libcrux.Quantize
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Models.Libcrux.vector.portable

def expand (d : I32) (a : I16) : Result I16 := do
  let i2 ← Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_i32 a
  let i3 ← libcrux_secrets.traits.Classify.Blanket.classify
      Models.Libcrux.I16.Insts.Libcrux_secretsTraitsScalar vector.traits.FIELD_MODULUS
  let i4 ← Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_i32 i3
  let decompressed ← i2 * i4
  let i5 ← decompressed <<< 1#i32
  let i6 ← 1#i32 <<< d
  let decompressed1 ← i5 + i6
  let i7 ← d + 1#i32
  let decompressed2 ← decompressed1 >>> i7
  Models.Libcrux.I32.Insts.Libcrux_secretsIntCastOps.as_i16 decompressed2

theorem expandSpec (n : Nat) (hn : n ≤ 11) (d : I32) (he : d.val = n)
    (k : Nat) (hk : k < 2^n) (a : I16) (ha : a.val = k) :
    expand d a ⦃ r => r.val = (roundRatio (k*q) (2^n) : Int) ⦄ := by
  have up : 2^n ≤ 2048 := Nat.pow_le_pow_right (by decide) hn
  unfold expand vector.traits.FIELD_MODULUS
  simp only [libcrux_secrets.traits.Classify.Blanket.classify, bind_ok]
  step with Reduction.widen a as ⟨x,hx⟩
  step with Reduction.widen 3329#i16 as ⟨y,hy⟩
  change y.val = 3329 at hy
  step as ⟨p,hp⟩
  rw [hx,ha,hy] at hp
  step as ⟨i,hi,_⟩
  step as ⟨j,hj,_⟩
  rw [Int.shiftLeft_eq,hp,I32.size_eq,Int.bmod_eq_of_le (by omega) (by omega)] at hi
  have pow : (2:Int)^n = ↑((2:Nat)^n) := by simp
  rw [Int.shiftLeft_eq,he,Int.toNat_natCast,one_mul,pow,I32.size_eq,
    Int.bmod_eq_of_le (by omega) (by omega)] at hj
  step as ⟨s,hs⟩
  step as ⟨b,hb⟩
  step as ⟨v,hv,_⟩
  have e : v.val = (roundRatio (k*q) (2^n) : Int) := by
    have e' : b.val.toNat = n+1 := by scalar_tac
    rw [hv, Int.shiftRight_eq_div_pow, e', hs, hi, hj, roundRatio, Int.natCast_ediv,
      pow_succ, q]
    push_cast
    congr 1 <;> ring
  have lt : roundRatio (k*q) (2^n) < 3329 := by
    unfold roundRatio q
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    omega
  step with Reduction.narrow v (by omega) (by omega) as ⟨r,hr⟩
  exact hr.trans e

theorem decompressBlock (n : Nat) (hn : n ≤ 11) (d : I32) (he : d.val = n)
    (f : Nat → Nat) (hf : ∀ j < 16, f j < 2^n) {v : PV} (hv : Digits f v) :
    ops.decompress_ciphertext_coefficient d v
      ⦃ r => Transform.Block 3328 (fun j => Models.Gaudi.decompress n (f j)) r ⦄ := by
  let run : Usize → Range → PV → Result (Flow PV) := fun i r x => do
    let a ← Array.index_usize x.elements i
    let t ← expand d a
    let b ← Array.update x.elements i t
    .ok (.cont (r, ⟨b⟩))
  have eq : ops.decompress_ciphertext_coefficient d v =
      loop (RangeBody run) (⟨0#usize,vector.traits.FIELD_ELEMENTS_IN_VECTOR⟩,v) := by
    simp only [run, expand, Aeneas.Std.bind_assoc]
    rfl
  rw [eq]
  apply mapLanes _ _ v hv run
  intro i r x hi hp
  unfold run
  step as ⟨a,ha⟩
  rw [getElem!_pos x.elements.val i.val (by scalar_tac), ← ha] at hp
  step with expandSpec n hn d he _ (hf i.val hi) a hp as ⟨t,ht⟩
  step as ⟨b,hb⟩
  subst b
  have lt : roundRatio (f i.val*q) (2^n) < 3329 := by
    have up : 2^n ≤ 2048 := Nat.pow_le_pow_right (by decide) hn
    have := hf i.val hi
    unfold roundRatio q
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    omega
  refine ⟨_,rfl,updated x i hi t _ ?_⟩
  exact ⟨by omega,by omega,by rw [ht,Int.cast_natCast]; rfl⟩

end MLKEM.Equivalence.Libcrux.Quantize
