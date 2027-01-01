import MLKEM.Equivalence.Libcrux.Codecs.Quantize

/-! The sign-mask test in one-bit compression is the rounded quotient
modulo two. The asymmetric endpoints come from the bitwise complement. -/

namespace MLKEM.Equivalence.Libcrux.Quantize
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Models.Libcrux.vector.portable

theorem absolute (a b : I16) (hb : b.val = a.val / 32768) :
    (b ^^^ a).val = if a.val < 0 then -a.val-1 else a.val := by
  split
  · have e : b = ⟨-1⟩ := by
      rw [IScalar.eq_equiv]
      change b.val = -1
      scalar_tac
    rw [e]
    change (BitVec.allOnes 16 ^^^ a.bv).toInt = -a.bv.toInt-1
    rw [BitVec.allOnes_xor]
    have := a.bv.isLt
    unfold BitVec.toInt
    rw [BitVec.toNat_not]
    change a.bv.toNat < 65536 at this
    split_ifs <;> omega
  · have e : b = 0#i16 := by scalar_tac
    rw [e]
    change (0#16 ^^^ a.bv).toInt = _
    rw [BitVec.zero_xor]
    rfl

theorem message (a : Coeff) (x : U16) (hx : x.val = a.val) :
    compress.compress_message_coefficient x ⦃ r => r.val = Models.Gaudi.compress 1 a ⦄ := by
  have bound : a.val < 3329 := ZMod.val_lt _
  have input : Models.Libcrux.U16.Insts.Libcrux_secretsIntCastOps.as_i16 x
      ⦃ r => r.val = (a.val : Int) ⦄ := by
    simp only [Models.Libcrux.U16.Insts.Libcrux_secretsIntCastOps.as_i16,
      libcrux_secrets.traits.Declassify.Blanket.declassify,
      libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok, spec_ok]
    change x.bv.toNat = a.val at hx
    change (x.bv.setWidth 16).toInt = _
    rw [BitVec.toInt_eq_toNat_of_lt, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hx]
    rw [BitVec.toNat_setWidth]
    omega
  unfold compress.compress_message_coefficient
  simp only [libcrux_secrets.traits.Classify.Blanket.classify, bind_ok]
  step with input as ⟨i,hi⟩
  step as ⟨s,hs⟩
  step as ⟨b,hb,_⟩
  rw [Int.shiftRight_eq_div_pow] at hb
  have ab := absolute s b hb
  step as ⟨u,hu,_⟩
  rw [ab] at hu
  have lu : 0 ≤ u.val ∧ u.val ≤ 1664 := by split at hu <;> omega
  step as ⟨d,hd⟩
  step as ⟨v,hv,_⟩
  rw [Int.shiftRight_eq_div_pow] at hv
  simp only [Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_u8,
    libcrux_secrets.traits.Declassify.Blanket.declassify,
    libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok]
  unfold Models.Gaudi.compress roundRatio q
  by_cases neg : d.val < 0
  · have val : v = ⟨-1⟩ := by rw [IScalar.eq_equiv]; change v.val = -1; omega
    rw [val]
    have eq : (2*(a.val*2^1)+3329)/(2*3329)%2^1 = 1 := by split at hu <;> omega
    rw [eq]
    exact (show Result.ok 1#u8 ⦃ r => r.val = 1 ⦄ by rw [spec_ok]; rfl)
  · have val : v = 0#i16 := by scalar_tac
    rw [val]
    have eq : (2*(a.val*2^1)+3329)/(2*3329)%2^1 = 0 := by split at hu <;> omega
    rw [eq]
    exact (show Result.ok 0#u8 ⦃ r => r.val = 0 ⦄ by rw [spec_ok]; rfl)

theorem fromByte (x : U8) :
    Models.Libcrux.U8.Insts.Libcrux_secretsIntCastOps.as_i16 x ⦃ r => r.val = (x.val : Int) ⦄ := by
  simp only [Models.Libcrux.U8.Insts.Libcrux_secretsIntCastOps.as_i16,
    libcrux_secrets.traits.Declassify.Blanket.declassify,
    libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok, spec_ok]
  change (x.bv.setWidth 16).toInt = (x.bv.toNat : Int)
  have := x.bv.isLt
  rw [BitVec.toInt_eq_toNat_of_lt, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_setWidth]; omega

theorem messageBlock {f : Transform.Values} {v : PV} (hv : Canonical f v) :
    ops.compress_1 v ⦃ r => Digits (fun j => Models.Gaudi.compress 1 (f j)) r ⦄ := by
  apply mapLanes _ _ v hv (fun i r x => do
    let a ← Array.index_usize x.elements i
    let b ← Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_u16 a
    let c ← compress.compress_message_coefficient b
    let z ← Models.Libcrux.U8.Insts.Libcrux_secretsIntCastOps.as_i16 c
    let t ← Array.update x.elements i z
    .ok (.cont (r, ⟨t⟩)))
  intro i r x hi hp
  step as ⟨a, ha⟩
  rw [getElem!_pos x.elements.val i.val (by scalar_tac), ← ha] at hp
  step with positive a (by omega) as ⟨b,hb⟩
  step with message (f i.val) b (by omega) as ⟨c,hc⟩
  step with fromByte c as ⟨z,hz⟩
  step as ⟨t,ht⟩
  subst t
  rw [hc] at hz
  exact ⟨_,rfl,updated x i hi z (fun a => a.val = ↑(Models.Gaudi.compress 1 (f i.val))) hz⟩

def zeroVector : PV := ⟨Array.repeat 16#usize 0#i16⟩

theorem negateBits {f : Nat → Nat} (hf : ∀ j < 16, f j < 2)
    {v : PV} (hv : Digits f v) :
    arithmetic.sub zeroVector v ⦃ r => Lanes (fun j a => a.val = -(f j : Int)) r ⦄ := by
  have zero : Lanes (fun _ x => x.val = 0) zeroVector := by
    intro j hj
    simp only [zeroVector, Array.repeat_val]
    rw [getElem!_pos _ _ (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
    rfl
  apply mapLanes _ _ zeroVector zero (fun i r x => do
    let a ← Array.index_usize v.elements i
    let b ← Array.index_usize x.elements i
    let d ← b - a
    let t ← Array.update x.elements i d
    .ok (.cont (r, ⟨t⟩)))
  intro i r x hi hp
  step as ⟨a,ha⟩
  step as ⟨b,hb⟩
  have e := hv i.val hi
  rw [getElem!_pos v.elements.val i.val (by scalar_tac), ← ha] at e
  rw [getElem!_pos x.elements.val i.val (by scalar_tac), ← hb] at hp
  have := hf i.val hi
  step as ⟨d,hd⟩
  step as ⟨t,ht⟩
  subst t
  refine ⟨_,rfl,updated x i hi d (fun a => a.val = -(f i.val : Int)) ?_⟩
  omega

theorem restore {f : Nat → Nat} (hf : ∀ j < 16, f j < 2)
    {v : PV} (hv : Digits f v) :
    ops.decompress_1 v ⦃ r => Transform.Block 3328 (fun j => Models.Gaudi.decompress 1 (f j)) r ⦄ := by
  change compress.decompress_1 v ⦃ _ ⦄
  have z : vector_type.zero = .ok zeroVector := Portable.zeroVector
  unfold compress.decompress_1
  rw [z,bind_ok]
  step with negateBits hf hv as ⟨w, hw⟩
  apply mapLanes _ _ w hw (fun i r x => do
    let a ← Array.index_usize x.elements i
    let b ← lift (a &&& 1665#i16)
    let t ← Array.update x.elements i b
    .ok (.cont (r, ⟨t⟩)))
  intro i r x hi hp
  step as ⟨a,ha⟩
  simp only [lift, bind_ok]
  step as ⟨t,ht⟩
  subst t
  refine ⟨_,rfl,updated x i hi (a &&& 1665#i16)
    (Transform.Bounded 3328 (Models.Gaudi.decompress 1 (f i.val))) ?_⟩
  rw [getElem!_pos x.elements.val i.val (by scalar_tac), ← ha] at hp
  have := hf i.val hi
  rcases show f i.val = 0 ∨ f i.val = 1 by omega with h|h
  · have eq : a = 0#i16 := by scalar_tac
    rw [h,eq]
    unfold Transform.Bounded
    decide +kernel
  · have eq : a = ⟨-1⟩ := by rw [IScalar.eq_equiv]; change a.val = -1; omega
    rw [h,eq]
    unfold Transform.Bounded
    decide +kernel

end MLKEM.Equivalence.Libcrux.Quantize
