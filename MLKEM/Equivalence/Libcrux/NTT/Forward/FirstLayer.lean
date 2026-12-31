import MLKEM.Equivalence.Libcrux.NTT.Forward.TransformBlocks

/-! The first layer pairs the two halves of the input polynomial.
Every coefficient initially has absolute value at most three. -/

namespace MLKEM.Equivalence.Libcrux.Transform
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

def row (x : RE) (i : Nat) (hi : i < 16) : PV :=
  Matrix.atIdx x.coefficients ⟨i, hi⟩

def values (f : Poly) (i : Nat) : Values := fun j => f.getD (i*16+j) 0

theorem firstRoot : (-1600 : Coeff) = zroot ^ 64 := by decide

def firstLayer (f : Poly) : Poly :=
  Vector.ofFn fun i =>
    if i.val < 128 then f.getD i.val 0 + f.getD (i.val+128) 0 * (-1600)
    else f.getD (i.val-128) 0 - f.getD i.val 0 * (-1600)

def Paired (f : Poly) (n : Nat) (x : RE) :=
  ∀ i (hi : i < 8),
    if i < n then
      Block 4803 (fun j => values f i j + values f (i+8) j * (-1600)) (row x i (by omega)) ∧
      Block 4803 (fun j => values f i j - values f (i+8) j * (-1600)) (row x (i+8) (by omega))
    else
      Block 3 (values f i) (row x i (by omega)) ∧
      Block 3 (values f (i+8)) (row x (i+8) (by omega))

theorem start (f : Poly) (x : RE) (h : Binomial.Centered 3 f x) : Paired f 0 x := by
  intro i hi
  rw [if_neg (by omega)]
  exact ⟨h i (by omega) (by scalar_tac), h (i+8) (by omega) (by scalar_tac)⟩

theorem finish (f : Poly) (x : RE) (h : Paired f 8 x) :
    Binomial.Centered 4803 (firstLayer f) x := by
  intro i hi hx j hj
  rw [Packing.getD _ _ (by omega), firstLayer, Vector.getElem_ofFn]
  dsimp only
  by_cases lo : i < 8
  · have H := h i lo
    rw [if_pos lo] at H
    rw [if_pos (by omega), show i*16+j+128 = (i+8)*16+j by omega]
    exact H.1 j hj
  · obtain ⟨u, hu, rfl⟩ : ∃ u < 8, i = u+8 := ⟨i-8, by omega, by omega⟩
    have H := h u hu
    rw [if_pos hu] at H
    rw [if_neg (by omega), show (u+8)*16+j-128 = u*16+j by omega]
    exact H.2 j hj

theorem pairedStep (f : Poly) (x : RE) (r r' : Range) (lt : r.start.val < 8)
    (hn : Matrix.Next r = .ok (some r.start, r')) (h : Paired f r.start.val x) :
    ntt.ntt_at_layer_7_loop.body ops 8#usize r x
      ⦃ z => ∃ a, z = .cont (r', a) ∧ Paired f (r.start.val+1) a ⦄ := by
  have pair := h r.start.val lt
  rw [if_neg (by omega)] at pair
  simp only [ntt.ntt_at_layer_7_loop.body, hn, bind_ok]
  step as ⟨i, hi⟩
  step as ⟨b, hb⟩
  have goodB : Block 3 (values f (r.start.val+8)) b := by
    rw [hb]
    have hb' : i.val < 16 := by omega
    change Block _ _ (row x i.val hb')
    have : row x i.val hb' = row x (r.start.val+8) (by omega) := by
      unfold row
      congr
    rw [this]
    exact pair.2
  step with firstFactor goodB as ⟨t, ht⟩
  step as ⟨a, ha⟩
  have goodA : Block 3 (values f r.start.val) a := by rw [ha]; exact pair.1
  step with sub goodA ht (by decide) as ⟨y, hy⟩
  step as ⟨v, hv⟩
  step as ⟨c, hc⟩
  have same : c = a := by
    rw [hc, ha]
    subst v
    change Matrix.atIdx (x.coefficients.set i y) ⟨r.start.val, by scalar_tac⟩ = _
    rw [Matrix.atSet, if_neg (by simp; omega)]
    rfl
  rw [same]
  step with add goodA ht (by decide) as ⟨z, hz⟩
  step as ⟨w, hw⟩
  subst w v
  refine ⟨_, rfl, ?_⟩
  intro j hj
  simp only [row, Matrix.atSet]
  by_cases eq : j = r.start.val
  · subst j
    simpa [hi] using And.intro hz hy
  · simp only [if_neg eq, if_neg (show j ≠ i.val by omega),
      if_neg (show j+8 ≠ r.start.val by omega), if_neg (show j+8 ≠ i.val by omega),
      show j < r.start.val+1 ↔ j < r.start.val by omega]
    exact h j hj

theorem layer7 (f : Poly) (x : RE) (h : Binomial.Centered 3 f x) :
    ntt.ntt_at_layer_7 ops x ⦃ r => Binomial.Centered 4803 (firstLayer f) r ⦄ := by
  have div : polynomial.VECTORS_IN_RING_ELEMENT / 2#usize = Result.ok 8#usize := by
    have sp : polynomial.VECTORS_IN_RING_ELEMENT / 2#usize ⦃ r => r = 8#usize ⦄ := by
      unfold polynomial.VECTORS_IN_RING_ELEMENT
      step
      scalar_tac
    obtain ⟨_, eq, rfl⟩ := spec_imp_exists sp
    exact eq
  unfold ntt.ntt_at_layer_7 ntt.ntt_at_layer_7_loop
  rw [div, bind_ok]
  apply Matrix.forRange 8#usize _ (Paired f) _ _ (start f x h)
  · intro r y _ _ hn hy
    simp only [ntt.ntt_at_layer_7_loop.body, hn, bind_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, finish f y hy⟩
  · intro r r' y lt _ hn hy
    exact pairedStep f y r r' lt hn hy

end MLKEM.Equivalence.Libcrux.Transform
