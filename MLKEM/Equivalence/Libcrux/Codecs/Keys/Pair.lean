import Mathlib.Tactic.IntervalCases
import MLKEM.Equivalence.Libcrux.Codecs.Keys.Packing
import MLKEM.Equivalence.Statements.Hashes

/-! The scalar Rust codec packs two coefficients into three bytes.
The disjoint masks turn bitwise OR into addition. The high bits discarded
by the encoder are zero for reduced coefficients. -/

namespace MLKEM.Equivalence.Libcrux.Portable
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP
open Models.Libcrux.vector.portable

abbrev PV := vector_type.PortableVector
abbrev ops := vector_type.PortableVector.Insts.Libcrux_ml_kemVectorTraitsOperations

theorem unpack (x y z : BitVec 8) :
    (((y.setWidth 16 &&& 15#16) <<< 8) ||| (x.setWidth 16 &&& 255#16)).toInt =
      ↑(x.toNat + y.toNat%16*256) ∧
    ((z.setWidth 16 <<< 4) ||| ((y.setWidth 16).sshiftRight 4 &&& 15#16)).toInt =
      ↑(y.toNat/16 + z.toNat*16) := by
  have a : ((y.setWidth 16 &&& 15#16) <<< 8) ||| (x.setWidth 16 &&& 255#16) =
      x.setWidth 16 + ((y.setWidth 4).setWidth 16 <<< 8) := by
    rw [BitVec.add_eq_or_of_and_eq_zero]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      interval_cases i <;> simp
  have b : (z.setWidth 16 <<< 4) ||| ((y.setWidth 16).sshiftRight 4 &&& 15#16) =
      (y >>> 4).setWidth 16 + (z.setWidth 16 <<< 4) := by
    rw [BitVec.sshiftRight_eq_of_msb_false (by
      rw [BitVec.msb_eq_false_iff_two_mul_lt, BitVec.toNat_setWidth]
      have := y.isLt
      omega), BitVec.add_eq_or_of_and_eq_zero]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      interval_cases i <;> simp
  rw [a, b]
  have hx := x.isLt
  have hy := y.isLt
  have hz := z.isLt
  constructor <;> rw [BitVec.toInt_eq_toNat_of_lt] <;>
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
      BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow] <;> omega

theorem decode (s : Slice U8) (hs : s.val.length = 3) :
    serialize.deserialize_12_int s ⦃ r =>
      r.1.val = ↑(s.val[0]!.val + (s.val[1]!.val%16)*256) ∧
      r.2.val = ↑(s.val[1]!.val/16 + s.val[2]!.val*16) ⦄ := by
  unfold serialize.deserialize_12_int
  have cast (a : U8) : Models.Libcrux.U8.Insts.Libcrux_secretsIntCastOps.as_i16 a =
      .ok ⟨a.bv.setWidth 16⟩ := by
    simp only [Models.Libcrux.U8.Insts.Libcrux_secretsIntCastOps.as_i16,
      libcrux_secrets.traits.Declassify.Blanket.declassify,
      libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok]
    rfl
  step
  rw [cast, bind_ok]
  step
  rw [cast, bind_ok]
  step
  rw [cast, bind_ok]
  step*
  simp only [IScalar.val, UScalar.val, r0_post1, i4_post1, i3_post1, i5_post1,
    r1_post1, i6_post1, i8_post1, i7_post1, i_post, i1_post, i2_post,
    getElem!_pos s.val (0 : Nat) (show 0 < s.val.length by omega),
    getElem!_pos s.val (1 : Nat) (show 1 < s.val.length by omega),
    getElem!_pos s.val (2 : Nat) (show 2 < s.val.length by omega)]
  exact unpack (s.val[0]'(by omega)).bv (s.val[1]'(by omega)).bv (s.val[2]'(by omega)).bv

private theorem pack (x y : BitVec 16) (hx : 0 ≤ x.toInt ∧ x.toInt < 3329)
    (hy : 0 ≤ y.toInt ∧ y.toInt < 3329) :
    ((x &&& 255#16).setWidth 8).toNat = x.toInt.toNat%256 ∧
    ((x.sshiftRight 8 ||| ((y &&& 15#16) <<< 4)).setWidth 8).toNat =
      x.toInt.toNat/256 + y.toInt.toNat%16*16 ∧
    ((y.sshiftRight 4 &&& 255#16).setWidth 8).toNat = y.toInt.toNat/16 := by
  have xn := x.isLt
  have yn := y.isLt
  unfold BitVec.toInt at *
  have a : (x &&& 255#16).setWidth 8 = x.setWidth 8 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  have b : (x.sshiftRight 8 ||| ((y &&& 15#16) <<< 4)).setWidth 8 =
      ((x >>> 8).setWidth 4).setWidth 8 + ((y.setWidth 4).setWidth 8 <<< 4) := by
    have h' : x >>> 8 = ((x >>> 8).setWidth 4).setWidth 16 := by
      rw [BitVec.toNat_eq]
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      omega
    rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega), h',
      BitVec.add_eq_or_of_and_eq_zero]
    all_goals
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      interval_cases i <;> simp
  have c : (y.sshiftRight 4 &&& 255#16).setWidth 8 = (y >>> 4).setWidth 8 := by
    rw [BitVec.sshiftRight_eq_of_msb_false (by rw [BitVec.msb_eq_false_iff_two_mul_lt]; omega)]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    interval_cases i <;> simp
  rw [a, b, c]
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.reducePow]
  exact ⟨by omega, by omega, by omega⟩

theorem encode (s : Slice I16) (hs : s.val.length = 2)
    (hx : 0 ≤ s.val[0]!.val ∧ s.val[0]!.val < 3329)
    (hy : 0 ≤ s.val[1]!.val ∧ s.val[1]!.val < 3329) :
    serialize.serialize_12_int s ⦃ r =>
      r.1.val = s.val[0]!.val.toNat%256 ∧
      r.2.1.val = s.val[0]!.val.toNat/256 + s.val[1]!.val.toNat%16*16 ∧
      r.2.2.val = s.val[1]!.val.toNat/16 ⦄ := by
  have cast (a : I16) : Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_u8 a =
      .ok ⟨a.bv.setWidth 8⟩ := by
    rw [← BitVec.signExtend_eq_setWidth_of_le _ (by decide : 8 ≤ 16)]
    simp only [Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_u8,
      libcrux_secrets.traits.Declassify.Blanket.declassify,
      libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok]
    rfl
  unfold serialize.serialize_12_int
  simp only [cast, bind_ok]
  step*
  simp only [IScalar.val, UScalar.val, i1_post1, i6_post1, i2_post1, i5_post1, i4_post1,
    i8_post1, i7_post1, i_post, i3_post,
    getElem!_pos s.val (0 : Nat) (by omega), getElem!_pos s.val (1 : Nat) (by omega)] at hx hy ⊢
  exact pack (s.val[0]'(by omega)).bv (s.val[1]'(by omega)).bv hx hy

end MLKEM.Equivalence.Libcrux.Portable
