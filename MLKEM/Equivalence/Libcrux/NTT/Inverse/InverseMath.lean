import MLKEM.Equivalence.Libcrux.NTT.Products.ProductBlock

/-! The inverse transform merges adjacent groups in reverse order.
Each stage is a sum over a contiguous interval of input coefficient pairs.
The inverse length and Montgomery correction are applied after the NTT. -/

namespace MLKEM.Equivalence.Libcrux.Inverse
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable
open Transform (Twiddle root zeta Block Bounded values row)

def phase (j : Nat) : Coeff := (zroot⁻¹) ^ (2*br j+1)

def Phases (n d : Nat) : Prop :=
  ∀ i : Fin n, ∀ k : Fin d,
    phase (2*d*i.val+k.val) ^ d = -root (2*n-1-i.val) ∧
    phase (2*d*i.val+d+k.val) ^ d = root (2*n-1-i.val)

theorem phases : Phases 64 1 ∧ Phases 32 2 ∧ Phases 16 4 ∧ Phases 8 8 ∧
    Phases 4 16 ∧ Phases 2 32 ∧ Phases 1 64 := by
  unfold Phases
  decide +kernel

def term (f : Poly) (k j : Nat) : Coeff :=
  f.getD (2*k+j%2) 0 * phase k ^ (j/2)

def series (f : Poly) (d start j : Nat) : Coeff :=
  ((List.range d).map (fun k => term f (start+k) j)).sum

def stage (f : Poly) (d : Nat) : Poly :=
  Vector.ofFn fun i => series f d (d*(i.val/(2*d))) (i.val%(2*d))

theorem start (f : Poly) : stage f 1 = f := by
  apply Vector.ext
  intro i hi
  simp only [stage, Vector.getElem_ofFn, series, term, List.range_one,
    Nat.one_mul, Nat.mul_one, Nat.mod_mod,
    Nat.div_eq_of_lt (Nat.mod_lt i (by decide : 0 < 2))]
  simp
  rw [Nat.div_add_mod, Packing.getD _ _ hi]

theorem read (f : Poly) (d i j : Nat) (hj : j < 2*d) (hi : 2*d*i+j < 256) :
    (stage f d).getD (2*d*i+j) 0 = series f d (d*i) j := by
  rw [Packing.getD _ _ hi, stage, Vector.getElem_ofFn, Nat.mul_add_div (by omega),
    Nat.mul_add_mod, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, Nat.add_zero]

theorem splitSeries (f : Poly) (d a j : Nat) :
    series f (2*d) a j = series f d a j + series f d (a+d) j := by
  unfold series
  rw [two_mul, List.range_add]
  simp only [List.map_append, List.map_map, List.sum_append, Function.comp_def, Nat.add_assoc]

theorem shift (f : Poly) (d a j : Nat) (z : Coeff)
    (h : ∀ k : Fin d, phase (a+k.val)^d = z) :
    series f d a (2*d+j) = series f d a j * z := by
  unfold series
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have e := h ⟨k,List.mem_range.mp hk⟩
  unfold term
  rw [show (2*d+j)%2 = j%2 by omega, show (2*d+j)/2 = j/2+d by omega, pow_add, e, mul_assoc]

def Layer (n b : Nat) (x y : Poly) : Prop :=
  ∀ i < n, ∀ j < b,
    let a := 2*b*i+j
    let u := x.getD a 0
    let v := x.getD (a+b) 0
    y.getD a 0 = u+v ∧ y.getD (a+b) 0 = (v-u)*root (2*n-1-i)

theorem layer (f : Poly) {n d : Nat} (h : Phases n d) (size : 2*(2*d)*n = 256) :
    Layer n (2*d) (stage f d) (stage f (2*d)) := by
  intro i hi j hj
  have endIdx := Nat.mul_le_mul_left (2*(2*d)) hi
  rw [Nat.mul_succ, size] at endIdx
  have a : 2*d*(2*i)+j = 2*(2*d)*i+j := by ring
  have c : 2*d*(2*i+1)+j = 2*(2*d)*i+j+2*d := by ring
  have left := read f d (2*i) j hj (by rw [a]; omega)
  have right := read f d (2*i+1) j hj (by rw [c]; omega)
  rw [a, show d*(2*i) = 2*d*i by ring] at left
  rw [c, show d*(2*i+1) = 2*d*i+d by ring] at right
  have lo := read f (2*d) i j (by omega) (by omega)
  have up := read f (2*d) i (2*d+j) (by omega) (by omega)
  rw [show 2*(2*d)*i+(2*d+j) = 2*(2*d)*i+j+2*d by omega] at up
  dsimp only
  rw [left, right, lo, up, splitSeries, splitSeries f d _ (2*d+j),
    shift f d _ j _ (fun k => (h ⟨i,hi⟩ k).1), shift f d _ j _ (fun k => (h ⟨i,hi⟩ k).2)]
  exact ⟨rfl, by ring⟩

def pending (f : Poly) : Poly := f.map (fun v => v * (128*169))

theorem finish (f : Poly) :
    stage (Product.scalePoly f) 128 = pending (Models.Gaudi.invntt f) := by
  apply Vector.ext
  intro i hi
  simp only [stage, pending, Vector.getElem_ofFn, Vector.getElem_map, Models.Gaudi.invntt, sum128,
    show 2*128 = 256 by decide, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, Nat.mul_zero,
    series, Nat.zero_add]
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro k hk
  have lt := List.mem_range.mp hk
  unfold term
  rw [Product.readScale _ _ (by omega), phase, pow_mul, Product.scaled]
  have e : (128 : Coeff)⁻¹ * 128 = 1 := by decide +kernel
  calc
    _ = (128 : Coeff)⁻¹ * 128 *
        (f.getD (2*k+i%2) 0 * 169 * ((zroot⁻¹) ^ (2*br k+1)) ^ (i/2)) := by rw [e, one_mul]
    _ = _ := by ring

end MLKEM.Equivalence.Libcrux.Inverse
