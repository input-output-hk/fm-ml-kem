import MLKEM.Equivalence.Libcrux.NTT.Forward.TransformBlocks

/-! Rust replaces division by q with a reciprocal multiplication.
The maximum dividend fits the precision of the approximation. -/

namespace MLKEM.Equivalence.Libcrux.Quantize
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Models.Libcrux.vector.portable

theorem reciprocal (x : Nat) (hx : x ≤ 3328*2048) :
    (x+1664)*10321340 / 2^35 = roundRatio x q := by
  unfold roundRatio q
  omega

theorem cast64 (x : U16) :
    Models.Libcrux.U16.Insts.Libcrux_secretsIntCastOps.as_u64 x ⦃ r => r.val = x.val ⦄ := by
  simp only [Models.Libcrux.U16.Insts.Libcrux_secretsIntCastOps.as_u64,
    libcrux_secrets.traits.Declassify.Blanket.declassify,
    libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok, spec_ok]
  change (x.bv.setWidth 64).toNat = x.bv.toNat
  have := x.bv.isLt
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]

theorem cast32 (x : U64) (h : x.val < 2^32) :
    Models.Libcrux.U64.Insts.Libcrux_secretsIntCastOps.as_u32 x ⦃ r => r.val = x.val ⦄ := by
  simp only [Models.Libcrux.U64.Insts.Libcrux_secretsIntCastOps.as_u32,
    libcrux_secrets.traits.Declassify.Blanket.declassify,
    libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok, spec_ok]
  change (x.bv.setWidth 32).toNat = x.bv.toNat
  change x.bv.toNat < 2^32 at h
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt h]

theorem cast16 (x : U32) (h : x.val < 32768) :
    Models.Libcrux.U32.Insts.Libcrux_secretsIntCastOps.as_i16 x ⦃ r => r.val = (x.val : Int) ⦄ := by
  simp only [Models.Libcrux.U32.Insts.Libcrux_secretsIntCastOps.as_i16,
    libcrux_secrets.traits.Declassify.Blanket.declassify,
    libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok, spec_ok]
  change (x.bv.setWidth 16).toInt = (x.bv.toNat : Int)
  change x.bv.toNat < 32768 at h
  rw [BitVec.toInt_eq_toNat_of_lt, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_setWidth]; omega

theorem low (d : U8) (hd : d.val ≤ 11) (x : U32) :
    arithmetic.get_n_least_significant_bits d x ⦃ r => r.val = x.val % 2^d.val ⦄ := by
  have up : 2^d.val ≤ 2048 := Nat.pow_le_pow_right (by decide) hd
  have pos : 0 < 2^d.val := by positivity
  unfold arithmetic.get_n_least_significant_bits
  step as ⟨p,hp,_⟩
  rw [Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by scalar_tac)] at hp
  step as ⟨m,hm⟩
  change (x.bv &&& m.bv).toNat = x.bv.toNat % 2^d.val
  rw [BitVec.toNat_and]
  change x.val &&& m.val = _
  rw [hm, hp, Nat.and_two_pow_sub_one_eq_mod]
  rfl

theorem coefficient (d : U8) (hd : d.val ≤ 11) (x : U16) (a : Coeff) (ha : x.val = a.val) :
    compress.compress_ciphertext_coefficient d x
      ⦃ r => r.val = (Models.Gaudi.compress d.val a : Int) ⦄ := by
  have up : 2^d.val ≤ 2048 := Nat.pow_le_pow_right (by decide) hd
  have bound : a.val < 3329 := ZMod.val_lt _
  have lt : a.val * 2^d.val ≤ 3328*2048 := Nat.mul_le_mul (by omega) up
  unfold compress.compress_ciphertext_coefficient
  step with cast64 x as ⟨i,hi⟩
  step as ⟨p,hp,_⟩
  rw [Nat.shiftLeft_eq, hi, ha, Nat.mod_eq_of_lt (by scalar_tac)] at hp
  step as ⟨u,hu⟩
  step as ⟨v,hv⟩
  step as ⟨w,hw,_⟩
  rw [Nat.shiftRight_eq_div_pow, hv, hu, hp] at hw
  step with cast32 w (by omega) as ⟨y,hy⟩
  step with low d hd y as ⟨z,hz⟩
  have sm : z.val < 32768 := by
    rw [hz]
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (by omega)
  step with cast16 z sm as ⟨r,hr⟩
  rw [hr,hz,hy,hw,reciprocal _ lt]
  rfl

end MLKEM.Equivalence.Libcrux.Quantize
