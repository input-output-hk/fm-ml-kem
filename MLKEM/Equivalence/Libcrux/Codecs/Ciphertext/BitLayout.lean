import MLKEM.Equivalence.Libcrux.Codecs.Quantize

/-! A window of bits in the pure serialization. Bit positions below the
window width select a bit of the source and higher positions are zero. -/

namespace MLKEM.Equivalence.Libcrux.Layout
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable Packing

theorem bound (w n o : Nat) (f : Nat → Nat) : bits w n o f < 2^n := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    unfold bits at *
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, pow_succ]
    have a := Nat.mod_lt (f ((o+n)/w) / 2^((o+n)%w)) (by decide : 0 < 2)
    generalize h : f ((o+n)/w) / 2^((o+n)%w) % 2 = b at *
    rcases show b = 0 ∨ b = 1 by omega with rfl|rfl <;> simp only [zero_mul,one_mul] <;> omega

theorem bitAt (w n o : Nat) (f : Nat → Nat) (i : Nat) :
    (bits w n o f).testBit i = (decide (i < n) &&
      (f ((o+i)/w)).testBit ((o+i)%w)) := by
  by_cases hi : i < n
  · rw [decide_eq_true hi, Bool.true_and]
    induction n with
    | zero => omega
    | succ n ih =>
      have lt := bound w n o f
      unfold bits at *
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Nat.add_comm, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ lt]
      split
      · exact ih (by assumption)
      · have : i = n := by omega
        subst i
        rw [Nat.sub_self,Nat.testBit_eq_decide_div_mod_eq,Nat.testBit_eq_decide_div_mod_eq]
        simp
  · rw [decide_eq_false hi,Bool.false_and]
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (bound _ _ _ _)
      (Nat.pow_le_pow_right (by decide) (by omega)))

def octet (n : Nat) : U8 := ⟨BitVec.ofNat 8 n⟩
def lane (w n : Nat) : I16 := ⟨(BitVec.ofNat w n).setWidth 16⟩

theorem readAt {α : Type} [Inhabited α] (s : Slice α) (j : Usize) (h : j.val < s.val.length)
    (a : α) (e : s.val[j.val]! = a) : Slice.index_usize s j = .ok a := by
  have sp : Slice.index_usize s j ⦃ r => r = a ⦄ := by
    step as ⟨x,hx⟩
    rw [getElem!_pos s.val j.val h] at e
    exact hx.trans e
  obtain ⟨_,eq,rfl⟩ := spec_imp_exists sp
  exact eq

theorem down (a : I16) : Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_u8 a =
    .ok ⟨a.bv.setWidth 8⟩ := by
  have e : a.bv.signExtend 8 = a.bv.setWidth 8 := by
    exact BitVec.signExtend_eq_setWidth_of_le _ (by decide)
  rw [← e]
  simp only [Models.Libcrux.I16.Insts.Libcrux_secretsIntCastOps.as_u8,
    libcrux_secrets.traits.Declassify.Blanket.declassify,
    libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok]
  rfl

theorem up (a : U8) : Models.Libcrux.U8.Insts.Libcrux_secretsIntCastOps.as_i16 a =
    .ok ⟨a.bv.setWidth 16⟩ := by
  simp only [Models.Libcrux.U8.Insts.Libcrux_secretsIntCastOps.as_i16,
    libcrux_secrets.traits.Declassify.Blanket.declassify,
    libcrux_secrets.traits.Classify.Blanket.classify, lift, bind_ok]
  rfl

theorem laneBv (w x : Nat) : (lane w x).bv = (BitVec.ofNat w x).setWidth 16 := rfl
theorem octetBv (x : Nat) : (octet x).bv = BitVec.ofNat 8 x := rfl

theorem atShift (x : BitVec 16) (d i : Nat) (h : i < 16) :
    (x.sshiftRight d)[i] = if d+i < 16 then x.getLsbD (d+i) else x.getLsbD 15 := by
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_sshiftRight,
    decide_eq_false (show ¬16 ≤ i by omega), BitVec.msb_eq_getLsbD_last]
  rfl

theorem uEq (a b : U8) (h : a.bv = b.bv) : a = b := by cases a; cases b; congr
theorem iEq (a b : I16) (h : a.bv = b.bv) : a = b := by cases a; cases b; congr

theorem atOfNat (w x i : Nat) (h : i < w) :
    (BitVec.ofNat w x)[i] = x.testBit i := by
  rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat, decide_eq_true h, Bool.true_and]

end MLKEM.Equivalence.Libcrux.Layout
