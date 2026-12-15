import Zswap.Equivalence.Libcrux.NTT.Montgomery

/-! A forward butterfly multiplies its second input by a Montgomery
twiddle and writes the sum and difference to two distinct lanes. -/

namespace Zswap.Equivalence.Libcrux.Transform
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

def Bounded (n : Nat) (x : Coeff) (a : I16) :=
  -(n : Int) ≤ a.val ∧ a.val ≤ (n : Int) ∧ (a.val : Coeff) = x

def Twiddle (z : Coeff) (b : I16) :=
  -3328 ≤ b.val ∧ b.val ≤ 3328 ∧ (b.val : Coeff) = z * 65536

def At (n : Nat) (x : Coeff) (v : PV) (i : Usize) := Bounded n x v.elements.val[i.val]!

def Butterfly (n : Nat) (x y z : Coeff) (v : PV) (i j : Usize) (w : PV) :=
  At (n+3328) (x + y*z) w i ∧ At (n+3328) (x - y*z) w j ∧
  ∀ l : Nat, l ≠ i.val → l ≠ j.val → w.elements.val[l]! = v.elements.val[l]!

theorem butterfly {n : Nat} {x y z : Coeff} (v : PV) (b : I16) (i j : Usize)
    (hi : i.val < 16) (hj : j.val < 16) (ne : i.val ≠ j.val)
    (hn : n+3328 ≤ 32767) (hx : At n x v i) (hy : At n y v j) (hz : Twiddle z b) :
    vector.portable.ntt.ntt_step v b i j ⦃ r => Butterfly n x y z v i j r ⦄ := by
  obtain ⟨hl, hu, he⟩ := hz
  unfold vector.portable.ntt.ntt_step
  simp only [libcrux_secrets.traits.Classify.Blanket.classify, bind_tc_ok]
  step as ⟨a, ha⟩
  unfold At at hx hy
  rw [getElem!_pos v.elements.val j.val (by scalar_tac), ← ha] at hy
  step with Reduction.twiddle a b hl hu z he as ⟨t, tl, tu, te⟩
  rw [hy.2.2] at te
  step as ⟨c, hc⟩
  rw [getElem!_pos v.elements.val i.val (by scalar_tac), ← hc] at hx
  obtain ⟨cl, cu, ce⟩ := hx
  step as ⟨minus, hm⟩
  step as ⟨plus, hp⟩
  step as ⟨r, hr⟩
  step as ⟨s, hs⟩
  subst s r
  have p : Bounded (n+3328) (x+y*z) plus :=
    ⟨by omega, by omega, by rw [hp, Int.cast_add, ce, te]⟩
  have m : Bounded (n+3328) (x-y*z) minus :=
    ⟨by omega, by omega, by rw [hm, Int.cast_sub, ce, te]⟩
  have li : i.val < (v.elements.set j minus).val.length := by scalar_tac
  have lj : j.val < v.elements.val.length := by scalar_tac
  rw [Array.set_val_eq] at li
  simp only [Butterfly, At, Array.set_val_eq]
  refine ⟨?_, ?_, ?_⟩
  · simpa [List.getElem?_set_self li] using p
  · simpa [List.getElem?_set_self lj, ne] using m
  · intro l a b
    simp_lists

end Zswap.Equivalence.Libcrux.Transform
