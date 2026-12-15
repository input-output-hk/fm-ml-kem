import MLKEM.Equivalence.Libcrux.NTT.Inverse.InverseMath
import MLKEM.Equivalence.Libcrux.NTT.Products.Accumulate

/-! Inverse butterflies reduce the sum and multiply the reversed
difference by the next descending table entry. A uniform bound of
8800 covers the four-term dot product and every intermediate layer. -/

namespace MLKEM.Equivalence.Libcrux.Inverse
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Transform (Twiddle root zeta Block Bounded values row)

open Transform (At Values)

def Pair (x y z : Coeff) (v : PV) (i j : Usize) (w : PV) :=
  At 8800 (x+y) w i ∧ At 8800 ((y-x)*z) w j ∧
  ∀ l : Nat, l ≠ i.val → l ≠ j.val → w.elements.val[l]! = v.elements.val[l]!

theorem butterfly {x y z : Coeff} (v : PV) (b : I16) (i j : Usize)
    (hi : i.val < 16) (hj : j.val < 16) (ne : i.val ≠ j.val)
    (hx : At 8800 x v i) (hy : At 8800 y v j) (hz : Twiddle z b) :
    vector.portable.ntt.inv_ntt_step v b i j ⦃ r => Pair x y z v i j r ⦄ := by
  obtain ⟨hl, hu, he⟩ := hz
  unfold vector.portable.ntt.inv_ntt_step
  simp only [libcrux_secrets.traits.Classify.Blanket.classify, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨c, hc⟩
  unfold At at hx hy
  rw [getElem!_pos v.elements.val j.val (by scalar_tac), ← ha] at hy
  rw [getElem!_pos v.elements.val i.val (by scalar_tac), ← hc] at hx
  obtain ⟨al, au, ae⟩ := hy
  obtain ⟨cl, cu, ce⟩ := hx
  step as ⟨minus, hm⟩
  step as ⟨plus, hp⟩
  step with Reduction.barrett plus (by omega) (by omega) as ⟨p, pl, pu, pe⟩
  step with Reduction.twiddle minus b hl hu z he as ⟨q, ql, qu, qe⟩
  step as ⟨r, hr⟩
  step as ⟨s, hs⟩
  subst s r
  have P : Bounded 8800 (x+y) p :=
    ⟨by omega, by omega, by rw [pe, hp, Int.cast_add, ce, ae, add_comm]⟩
  have Q : Bounded 8800 ((y-x)*z) q :=
    ⟨by omega, by omega, by rw [qe, hm, Int.cast_sub, ce, ae]⟩
  have li : i.val < v.elements.val.length := by scalar_tac
  have lj : j.val < (v.elements.set i p).val.length := by scalar_tac
  rw [Array.set_val_eq] at lj
  simp only [Pair, At, Array.set_val_eq]
  refine ⟨?_, ?_, ?_⟩
  · simpa [List.getElem?_set_self li, ne.symm] using P
  · simpa [List.getElem?_set_self lj] using Q
  · intro l a b
    simp_lists

theorem reduce {f : Values} {v : PV} (h : Block 17600 f v) :
    ops.barrett_reduce v ⦃ r => Block 8800 f r ⦄ := by
  apply mapLanes _ _ v h (fun j r x => do
    let a ← Array.index_usize x.elements j
    let t ← vector.portable.arithmetic.barrett_reduce_element a
    let b ← Array.update x.elements j t
    .ok (.cont (r, ⟨b⟩)))
  intro j r x hj hp
  step as ⟨a, ha⟩
  rw [getElem!_pos x.elements.val j.val (by scalar_tac), ← ha] at hp
  obtain ⟨lo, hi, val⟩ := hp
  step with Reduction.barrett a (by omega) (by omega) as ⟨t, hl, hu, he⟩
  step as ⟨b, hb⟩
  subst b
  refine ⟨_, rfl, Portable.updated x j hj t _ ?_⟩
  exact ⟨by omega, by omega, he.trans val⟩

theorem acrossBlocks {z : Coeff} {c : I16} {f g : Values} {a b : PV}
    (ha : Block 8800 f a) (hb : Block 8800 g b) (hc : Twiddle z c) :
    invert_ntt.inv_ntt_layer_int_vec_step_reduce ops a b c ⦃ r =>
      Block 8800 (fun j => f j + g j) r.1 ∧
      Block 8800 (fun j => (g j - f j)*z) r.2 ⦄ := by
  unfold invert_ntt.inv_ntt_layer_int_vec_step_reduce
  step with Transform.sub hb ha (by decide) as ⟨u, hu⟩
  step with Transform.add ha hb (by decide) as ⟨v, hv⟩
  step with reduce hv as ⟨x, hx⟩
  step with Transform.multiply hu hc as ⟨y, hy⟩
  refine ⟨hx, ?_⟩
  intro j hj
  obtain ⟨lo,up,eq⟩ := hy j hj
  exact ⟨by omega, by omega, eq⟩

end MLKEM.Equivalence.Libcrux.Inverse
