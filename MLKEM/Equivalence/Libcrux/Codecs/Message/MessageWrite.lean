import MLKEM.Equivalence.Libcrux.Codecs.Message.MessageRead

/-! The two output bytes of each message vector use increasing bit order. -/

namespace MLKEM.Equivalence.Libcrux.Message
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Quantize

def word (f : Nat → Nat) (off n : Nat) :=
  ((List.range n).map (fun j => f (off+j) * 2^j)).sum

theorem pushBit (x y : U8) (n : Nat) (hx : x.val < 2^n) (hy : y.val % 2^n = 0)
    (lt : x.val + y.val < 256) : (x ||| y).val = x.val + y.val := by
  have zero : x.bv &&& y.bv = 0#8 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change x.val &&& y.val = 0
    rw [← Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left hx), Nat.and_mod_two_pow, hy, Nat.and_zero]
  change (x.bv ||| y.bv).toNat = _
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ zero, BitVec.toNat_add]
  exact Nat.mod_eq_of_lt lt

def Acc (f : Nat → Nat) (off n : Nat) (v : U8) :=
  v.val = word f off n ∧ v.val < 2^n

theorem append {f : Nat → Nat} {off n : Nat} {x y : U8} (h : Acc f off n x)
    (hn : n < 8) (hy : y.val = f (off+n) * 2^n % U8.size) (le : f (off+n) < 2) :
    Acc f off (n+1) (x ||| y) := by
  have sm : 2^n ≤ 128 := Nat.pow_le_pow_right (by decide) (by omega : n ≤ 7)
  have bound : f (off+n)*2^n ≤ 2^n := by
    rcases show f (off+n) = 0 ∨ f (off+n) = 1 by omega with h|h <;> simp [h]
  rw [Nat.mod_eq_of_lt (by scalar_tac)] at hy
  obtain ⟨eq,hx⟩ := h
  have add := pushBit x y n hx (by rw [hy,Nat.mul_mod_left]) (by omega)
  constructor
  · rw [add,eq,hy,word,word,List.range_succ,List.map_append,List.sum_append]
    simp
  · rw [add,pow_succ]
    omega

theorem castByte (a : I16) (n : Nat) (ha : a.val = n) (hn : n < 2) :
    Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_u8 a ⦃ r => r.val = n ⦄ := by
  simp only [Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_u8,
    libcrux_secrets.traits.Declassify.Blanket.declassify,
    libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok]
  rcases show n = 0 ∨ n = 1 by omega with rfl|rfl
  · have eq : a = 0#i16 := by scalar_tac
    rw [eq]
    exact (show Result.ok 0#u8 ⦃ r => r.val = 0 ⦄ by rw [spec_ok]; rfl)
  · have eq : a = 1#i16 := by scalar_tac
    rw [eq]
    exact (show Result.ok 1#u8 ⦃ r => r.val = 1 ⦄ by rw [spec_ok]; rfl)

theorem one {f : Nat → Nat} {off : Nat} {x : U8} (h : x.val = f off) (lt : f off < 2) :
    Acc f off 1 x := by
  simp [Acc, word,h,lt]

theorem packRaw (f : Nat → Nat) (hf : ∀ i < 16, f i < 2) {v : PV} (hv : Digits f v) :
    vector.portable.serialize.serialize_1 v ⦃ r => ∀ j < 2, Acc f (8*j) 8 r.val[j]! ⦄ := by
  unfold vector.portable.serialize.serialize_1
  step as ⟨a0, ha0⟩
  have read0 := hv 0 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha0] at read0
  step with castByte a0 _ read0 (hf _ (by decide)) as ⟨b0, hb0⟩
  have p0 := one hb0 (hf _ (by decide))
  step as ⟨a1, ha1⟩
  have read1 := hv 1 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha1] at read1
  step with castByte a1 _ read1 (hf _ (by decide)) as ⟨b1, hb1⟩
  step as ⟨c1, hc1, _⟩
  rw [hb1, Nat.shiftLeft_eq] at hc1
  step as ⟨v1, he1, _⟩
  have p1 : Acc f 0 2 v1 := by
    unfold Acc
    rw [he1]
    exact append p0 (by decide) hc1 (hf _ (by decide))
  step as ⟨a2, ha2⟩
  have read2 := hv 2 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha2] at read2
  step with castByte a2 _ read2 (hf _ (by decide)) as ⟨b2, hb2⟩
  step as ⟨c2, hc2, _⟩
  rw [hb2, Nat.shiftLeft_eq] at hc2
  step as ⟨v2, he2, _⟩
  have p2 : Acc f 0 3 v2 := by
    unfold Acc
    rw [he2]
    exact append p1 (by decide) hc2 (hf _ (by decide))
  step as ⟨a3, ha3⟩
  have read3 := hv 3 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha3] at read3
  step with castByte a3 _ read3 (hf _ (by decide)) as ⟨b3, hb3⟩
  step as ⟨c3, hc3, _⟩
  rw [hb3, Nat.shiftLeft_eq] at hc3
  step as ⟨v3, he3, _⟩
  have p3 : Acc f 0 4 v3 := by
    unfold Acc
    rw [he3]
    exact append p2 (by decide) hc3 (hf _ (by decide))
  step as ⟨a4, ha4⟩
  have read4 := hv 4 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha4] at read4
  step with castByte a4 _ read4 (hf _ (by decide)) as ⟨b4, hb4⟩
  step as ⟨c4, hc4, _⟩
  rw [hb4, Nat.shiftLeft_eq] at hc4
  step as ⟨v4, he4, _⟩
  have p4 : Acc f 0 5 v4 := by
    unfold Acc
    rw [he4]
    exact append p3 (by decide) hc4 (hf _ (by decide))
  step as ⟨a5, ha5⟩
  have read5 := hv 5 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha5] at read5
  step with castByte a5 _ read5 (hf _ (by decide)) as ⟨b5, hb5⟩
  step as ⟨c5, hc5, _⟩
  rw [hb5, Nat.shiftLeft_eq] at hc5
  step as ⟨v5, he5, _⟩
  have p5 : Acc f 0 6 v5 := by
    unfold Acc
    rw [he5]
    exact append p4 (by decide) hc5 (hf _ (by decide))
  step as ⟨a6, ha6⟩
  have read6 := hv 6 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha6] at read6
  step with castByte a6 _ read6 (hf _ (by decide)) as ⟨b6, hb6⟩
  step as ⟨c6, hc6, _⟩
  rw [hb6, Nat.shiftLeft_eq] at hc6
  step as ⟨v6, he6, _⟩
  have p6 : Acc f 0 7 v6 := by
    unfold Acc
    rw [he6]
    exact append p5 (by decide) hc6 (hf _ (by decide))
  step as ⟨a7, ha7⟩
  have read7 := hv 7 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha7] at read7
  step with castByte a7 _ read7 (hf _ (by decide)) as ⟨b7, hb7⟩
  step as ⟨c7, hc7, _⟩
  rw [hb7, Nat.shiftLeft_eq] at hc7
  step as ⟨v7, he7, _⟩
  have p7 : Acc f 0 8 v7 := by
    unfold Acc
    rw [he7]
    exact append p6 (by decide) hc7 (hf _ (by decide))
  step as ⟨a8, ha8⟩
  have read8 := hv 8 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha8] at read8
  step with castByte a8 _ read8 (hf _ (by decide)) as ⟨b8, hb8⟩
  have p8 := one hb8 (hf _ (by decide))
  step as ⟨a9, ha9⟩
  have read9 := hv 9 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha9] at read9
  step with castByte a9 _ read9 (hf _ (by decide)) as ⟨b9, hb9⟩
  step as ⟨c9, hc9, _⟩
  rw [hb9, Nat.shiftLeft_eq] at hc9
  step as ⟨v9, he9, _⟩
  have p9 : Acc f 8 2 v9 := by
    unfold Acc
    rw [he9]
    exact append p8 (by decide) hc9 (hf _ (by decide))
  step as ⟨a10, ha10⟩
  have read10 := hv 10 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha10] at read10
  step with castByte a10 _ read10 (hf _ (by decide)) as ⟨b10, hb10⟩
  step as ⟨c10, hc10, _⟩
  rw [hb10, Nat.shiftLeft_eq] at hc10
  step as ⟨v10, he10, _⟩
  have p10 : Acc f 8 3 v10 := by
    unfold Acc
    rw [he10]
    exact append p9 (by decide) hc10 (hf _ (by decide))
  step as ⟨a11, ha11⟩
  have read11 := hv 11 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha11] at read11
  step with castByte a11 _ read11 (hf _ (by decide)) as ⟨b11, hb11⟩
  step as ⟨c11, hc11, _⟩
  rw [hb11, Nat.shiftLeft_eq] at hc11
  step as ⟨v11, he11, _⟩
  have p11 : Acc f 8 4 v11 := by
    unfold Acc
    rw [he11]
    exact append p10 (by decide) hc11 (hf _ (by decide))
  step as ⟨a12, ha12⟩
  have read12 := hv 12 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha12] at read12
  step with castByte a12 _ read12 (hf _ (by decide)) as ⟨b12, hb12⟩
  step as ⟨c12, hc12, _⟩
  rw [hb12, Nat.shiftLeft_eq] at hc12
  step as ⟨v12, he12, _⟩
  have p12 : Acc f 8 5 v12 := by
    unfold Acc
    rw [he12]
    exact append p11 (by decide) hc12 (hf _ (by decide))
  step as ⟨a13, ha13⟩
  have read13 := hv 13 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha13] at read13
  step with castByte a13 _ read13 (hf _ (by decide)) as ⟨b13, hb13⟩
  step as ⟨c13, hc13, _⟩
  rw [hb13, Nat.shiftLeft_eq] at hc13
  step as ⟨v13, he13, _⟩
  have p13 : Acc f 8 6 v13 := by
    unfold Acc
    rw [he13]
    exact append p12 (by decide) hc13 (hf _ (by decide))
  step as ⟨a14, ha14⟩
  have read14 := hv 14 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha14] at read14
  step with castByte a14 _ read14 (hf _ (by decide)) as ⟨b14, hb14⟩
  step as ⟨c14, hc14, _⟩
  rw [hb14, Nat.shiftLeft_eq] at hc14
  step as ⟨v14, he14, _⟩
  have p14 : Acc f 8 7 v14 := by
    unfold Acc
    rw [he14]
    exact append p13 (by decide) hc14 (hf _ (by decide))
  step as ⟨a15, ha15⟩
  have read15 := hv 15 (by decide)
  rw [getElem!_pos _ _ (by scalar_tac), ← ha15] at read15
  step with castByte a15 _ read15 (hf _ (by decide)) as ⟨b15, hb15⟩
  step as ⟨c15, hc15, _⟩
  rw [hb15, Nat.shiftLeft_eq] at hc15
  step as ⟨v15, he15, _⟩
  have p15 : Acc f 8 8 v15 := by
    unfold Acc
    rw [he15]
    exact append p14 (by decide) hc15 (hf _ (by decide))
  intro j hj
  interval_cases j <;> assumption

theorem pack (m : Poly) (i : Nat) (hi : i < 16) {v : PV}
    (hv : Digits (fun k => Models.Gaudi.compress 1 (Transform.values m i k)) v) :
    ops.serialize_1 v ⦃ r => ∀ j < 2,
      r.val[j]! = byte ((encode1 m).getD (2*i+j) 0) ⦄ := by
  let f := fun k => Models.Gaudi.compress 1 (Transform.values m i k)
  have hf (k : Nat) (_ : k < 16) : f k < 2 := Nat.mod_lt _ (by decide)
  obtain ⟨r,eq,h⟩ := spec_imp_exists (packRaw f hf hv)
  have out : ops.serialize_1 v = .ok r := by
    change vector.portable.serialize_1 v = _
    rw [vector.portable.serialize_1, eq, bind_ok]
    rfl
  rw [out,spec_ok]
  intro j hj
  rw [UScalar.eq_equiv, (h j hj).1, Packing.getD _ _ (by omega), encode1, byteEncode, Vector.getElem_ofFn]
  have e : ((List.range 8).map (fun k =>
      ((m.map (Models.Gaudi.compress 1)).getD ((8*(2*i+j)+k)/1) 0 /
        2^((8*(2*i+j)+k)%1) % 2)*2^k)).sum = word f (8*j) 8 := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro k hk
    have := List.mem_range.mp hk
    have a : 8*(2*i+j)+k = i*16+(8*j+k) := by omega
    have l : i*16+(8*j+k) < 256 := by omega
    simp only [Nat.div_one,Nat.mod_one,pow_zero,a,Packing.getD _ _ l,Vector.getElem_map]
    unfold f Transform.values
    rw [Packing.getD _ _ l, Nat.mod_eq_of_lt (by exact Nat.mod_lt _ (by decide))]
  dsimp only
  rw [e]
  exact (Noise.byteVal _ (by rw [← (h j hj).1]; exact (h j hj).2)).symm

end MLKEM.Equivalence.Libcrux.Message
