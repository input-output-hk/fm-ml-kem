import MLKEM.Equivalence.Libcrux.NTT.Forward.FirstLayer
import MLKEM.Equivalence.Libcrux.NTT.Forward.Twiddles

/-! A group contains one residue class of input positions. Halving
the stride combines the even and odd terms of the next geometric sum. -/

namespace MLKEM.Equivalence.Libcrux.Transform
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

def weight (stride group : Nat) : Coeff := zroot ^ (stride/2 + 2*br group)

def series (f : Poly) (n stride group j : Nat) : Coeff :=
  ((List.range n).map (fun k => f.getD (stride*k+j) 0 * weight stride group ^ k)).sum

def stage (f : Poly) (n stride : Nat) : Poly :=
  Vector.ofFn fun i => series f n stride (i.val / stride) (i.val % stride)

theorem finalStage (f : Poly) : stage f 128 2 = Models.Gaudi.ntt f := by
  apply Vector.ext
  intro i hi
  simp only [stage, Models.Gaudi.ntt, series, sum128, weight, Vector.getElem_ofFn, pow_mul]
  have e : 2/2 + 2*br (i/2) = 2*br (i/2)+1 := by omega
  rw [e]

theorem splitSum (n : Nat) (f : Nat → Coeff) :
    ((List.range (2*n)).map f).sum =
      ((List.range n).map (fun i => f (2*i))).sum +
      ((List.range n).map (fun i => f (2*i+1))).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, List.range_succ, List.range_succ (n := 2*n), List.range_succ (n := n)]
    simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, ih]
    ring

def Roots (n b : Nat) : Prop :=
  ∀ i : Fin n,
    weight b (2*i.val) = root (n+i.val) ∧ weight b (2*i.val+1) = -root (n+i.val) ∧
    root (n+i.val) ^ 2 = weight (2*b) i.val

theorem roots : Roots 1 128 ∧ Roots 2 64 ∧ Roots 4 32 ∧ Roots 8 16 ∧
    Roots 16 8 ∧ Roots 32 4 ∧ Roots 64 2 := by
  unfold Roots
  decide +kernel

theorem splitSeries (f : Poly) (n b i k j : Nat) (z : Coeff)
    (hz : weight b k = z) (hs : z^2 = weight (2*b) i) :
    series f (2*n) b k j =
      series f n (2*b) i j + series f n (2*b) i (b+j) * z := by
  unfold series
  rw [splitSum, ← List.sum_map_mul_right]
  congr 1
  · apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    rw [hz, pow_mul, hs, show b*(2*u)+j = 2*b*u+j by ring]
  · apply congrArg List.sum
    apply List.map_congr_left
    intro u _
    rw [hz, pow_succ, pow_mul, hs, show b*(2*u+1)+j = 2*b*u+(b+j) by ring, ← mul_assoc (f.getD _ _)]

theorem stageValue (f : Poly) (n b i j : Nat) (hj : j < b) (hi : b*i+j < 256) :
    (stage f n b).getD (b*i+j) 0 = series f n b i j := by
  rw [Packing.getD _ _ hi, stage, Vector.getElem_ofFn, Nat.mul_add_div (by omega),
    Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero]

theorem pair (f : Poly) {n b : Nat} (h : Roots n b) (size : 2*b*n = 256)
    (i j : Nat) (hi : i < n) (hj : j < b) :
    let a := 2*b*i+j
    let x := (stage f n (2*b)).getD a 0
    let y := (stage f n (2*b)).getD (a+b) 0
    let out := stage f (2*n) b
    out.getD a 0 = x + y * root (n+i) ∧ out.getD (a+b) 0 = x - y * root (n+i) := by
  obtain ⟨hl, hr, sq⟩ := h ⟨i, hi⟩
  have endIdx := Nat.mul_le_mul_left (2*b) hi
  rw [Nat.mul_succ, size] at endIdx
  have low := stageValue f n (2*b) i j (by omega) (by omega)
  have high := stageValue f n (2*b) i (b+j) (by omega) (by omega)
  have a : b*(2*i)+j = 2*b*i+j := by ring
  have c : b*(2*i+1)+j = 2*b*i+j+b := by ring
  have left := stageValue f (2*n) b (2*i) j hj (by rw [a]; omega)
  have right := stageValue f (2*n) b (2*i+1) j hj (by rw [c]; omega)
  rw [a, splitSeries f n b i _ j _ hl sq] at left
  rw [c, splitSeries f n b i _ j _ hr (by rw [neg_sq, sq]), mul_neg, ← sub_eq_add_neg] at right
  dsimp only
  rw [low, show 2*b*i+j+b = 2*b*i+(b+j) by omega, high]
  exact ⟨left, by rwa [show 2*b*i+(b+j) = 2*b*i+j+b by omega]⟩

theorem initialStage (f : Poly) : stage f 1 256 = f := by
  apply Vector.ext
  intro i hi
  simp [stage, series, Nat.mod_eq_of_lt hi, Packing.getD _ _ hi]

theorem firstStage (f : Poly) : stage f 2 128 = firstLayer f := by
  have one : root 1 = (-1600 : Coeff) := by decide
  have pairAt (i : Nat) (hi : i < 128) := pair f roots.1 (by decide) 0 i (by decide) hi
  apply Vector.ext
  intro i hi
  rw [firstLayer, Vector.getElem_ofFn]
  split
  · rename_i lo
    have h := (pairAt i lo).1
    change (stage f 2 128).getD (0+i) 0 = _ at h
    rw [initialStage, one, Nat.zero_add, Packing.getD _ _ hi] at h
    exact h
  · have h := (pairAt (i-128) (by omega)).2
    change (stage f 2 128).getD (0+(i-128)+128) 0 = _ at h
    rename_i neg
    change ¬i < 128 at neg
    have e : (i - 128 : Nat) + 128 = i := Nat.sub_add_cancel (by omega)
    rw [initialStage, one, Nat.zero_add, e, Packing.getD _ _ hi] at h
    exact h

/-- Each layer obligation pairs positions separated by its stride.
The two inputs and outputs refer to the same locations in the array. -/
def Layer (n b : Nat) (x y : Poly) : Prop :=
  ∀ i < n, ∀ j < b,
    let a := 2*b*i+j
    let u := x.getD a 0
    let t := x.getD (a+b) 0 * root (n+i)
    y.getD a 0 = u+t ∧ y.getD (a+b) 0 = u-t

theorem unique {n b : Nat} (size : 2*b*n = 256) {x y z : Poly}
    (hy : Layer n b x y) (hz : Layer n b x z) : y = z := by
  apply Vector.ext
  intro k hk
  let i := k/(2*b)
  let j := k%(2*b)
  have hi : i < n := (Nat.div_lt_iff_lt_mul (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.zero_mul] at size
    contradiction)).mpr (by rw [Nat.mul_comm, size]; exact hk)
  have hj : j < 2*b := Nat.mod_lt _ (by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.zero_mul] at size
    contradiction)
  have e : 2*b*i+j = k := Nat.div_add_mod k (2*b)
  suffices y.getD k 0 = z.getD k 0 by simpa only [Packing.getD _ _ hk] using this
  by_cases lo : j < b
  · rw [← e]
    exact (hy i hi j lo).1.trans (hz i hi j lo).1.symm
  · rw [show k = 2*b*i+(j-b)+b by omega]
    exact (hy i hi (j-b) (by omega)).2.trans (hz i hi (j-b) (by omega)).2.symm

theorem layerStage (f : Poly) {n b : Nat} (h : Roots n b) (size : 2*b*n = 256) :
    Layer n b (stage f n (2*b)) (stage f (2*n) b) :=
  fun i hi j hj => pair f h size i j hi hj

def Schedule (x y : Poly) : Prop :=
  ∃ x2 x3 x4 x5 x6,
    Layer 2 64 x x2 ∧ Layer 4 32 x2 x3 ∧ Layer 8 16 x3 x4 ∧
    Layer 16 8 x4 x5 ∧ Layer 32 4 x5 x6 ∧ Layer 64 2 x6 y

/-- After the special first layer the six remaining layers have a
unique result, exactly the direct NTT over the field. -/
theorem schedule (f y : Poly) : Schedule (firstLayer f) y ↔ y = Models.Gaudi.ntt f := by
  obtain ⟨_, h2, h4, h8, h16, h32, h64⟩ := roots
  rw [← firstStage, ← finalStage]
  constructor
  · rintro ⟨x2, x3, x4, x5, x6, a, b, c, d, e, g⟩
    have := unique (by decide) a (layerStage f h2 (by decide))
    subst x2
    have := unique (by decide) b (layerStage f h4 (by decide))
    subst x3
    have := unique (by decide) c (layerStage f h8 (by decide))
    subst x4
    have := unique (by decide) d (layerStage f h16 (by decide))
    subst x5
    have := unique (by decide) e (layerStage f h32 (by decide))
    subst x6
    exact unique (by decide) g (layerStage f h64 (by decide))
  · rintro rfl
    exact ⟨stage f 4 64, stage f 8 32, stage f 16 16, stage f 32 8, stage f 64 4,
      layerStage f h2 (by decide), layerStage f h4 (by decide), layerStage f h8 (by decide),
      layerStage f h16 (by decide), layerStage f h32 (by decide), layerStage f h64 (by decide)⟩

end MLKEM.Equivalence.Libcrux.Transform
