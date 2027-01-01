import MLKEM.Equivalence.Libcrux.Codecs.Reciprocal

/-! Convert signed representatives to canonical ones and round each
coefficient to the target width. -/

namespace MLKEM.Equivalence.Libcrux.Quantize
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Models.Libcrux.vector.portable

def Canonical (f : Transform.Values) (v : PV) : Prop :=
  Lanes (fun j a => a.val = ((f j).val : Int)) v

def Digits (f : Nat → Nat) (v : PV) : Prop :=
  Lanes (fun j a => a.val = (f j : Int)) v

theorem canonical {f : Transform.Values} {v : PV} (hv : Transform.Block 1664 f v) :
    serialize.to_unsigned_field_modulus ops v ⦃ r => Canonical f r ⦄ := by
  change arithmetic.to_unsigned_representative v ⦃ _ ⦄
  unfold arithmetic.to_unsigned_representative
  step with Portable.shift v as ⟨w, hw⟩
  step with Portable.mask v w hw as ⟨u, hu⟩
  apply Portable.correctLanes (fun j => ((f j).val : Int)) v u hu
  intro j hj
  obtain ⟨lo,up,e⟩ := hv j hj
  rw [Reduction.correct _ (by omega) (by omega), e]

theorem positive (x : I16) (lo : 0 ≤ x.val) :
    Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_u16 x ⦃ r => (r.val : Int) = x.val ⦄ := by
  simp only [Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_u16,
    libcrux_secrets.traits.Declassify.Blanket.declassify,
    libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok, spec_ok]
  change ((x.bv.signExtend 16).toNat : Int) = x.bv.toInt
  rw [BitVec.signExtend_eq]
  change 0 ≤ x.bv.toInt at lo
  have := x.bv.isLt
  unfold BitVec.toInt at *
  split <;> omega

theorem bits (n : Nat) (hd : n ≤ 11) (d : I32) (he : d.val = n) :
    (IScalar.hcast .U8 d).val = n := by
  change (d.bv.signExtend 8).toNat = n
  change d.bv.toInt = n at he
  rw [BitVec.toNat_signExtend]
  have := d.bv.isLt
  unfold BitVec.toInt at he
  simp only [BitVec.toNat_setWidth]
  split <;> omega

theorem compressBlock (n : Nat) (hd : n ≤ 11) (d : I32) (he : d.val = n)
    {f : Transform.Values} {v : PV} (hv : Canonical f v) :
    ops.compress d v ⦃ r => Digits (fun j => Models.Gaudi.compress n (f j)) r ⦄ := by
  apply mapLanes _ _ v hv (fun i r x => do
    let k ← lift (IScalar.hcast .U8 d)
    let a ← Array.index_usize x.elements i
    let b ← Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_u16 a
    let c ← compress.compress_ciphertext_coefficient k b
    let z ← Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_i16 c
    let t ← Array.update x.elements i z
    .ok (.cont (r, ⟨t⟩)))
  intro i r x hi hp
  simp only [lift, bind_ok]
  step as ⟨a, ha⟩
  rw [getElem!_pos x.elements.val i.val (by scalar_tac), ← ha] at hp
  step with positive a (by omega) as ⟨b,hb⟩
  have eq := bits n hd d he
  step with coefficient _ (eq.le.trans hd) b (f i.val) (by omega) as ⟨c,hc⟩
  rw [eq] at hc
  have idCast : Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_i16 c = .ok c := by
    simp only [Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_i16,
      libcrux_secrets.traits.Declassify.Blanket.declassify,
      libcrux_secrets.traits.Classify.Blanket.classify, bind_ok]
  rw [idCast, bind_ok]
  step as ⟨t,ht⟩
  subst t
  exact ⟨_,rfl,updated x i hi c (fun a => a.val = ↑(Models.Gaudi.compress n (f i.val))) hc⟩

end MLKEM.Equivalence.Libcrux.Quantize
