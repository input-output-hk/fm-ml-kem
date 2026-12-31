import MLKEM.Equivalence.Libcrux.NTT.Forward.Butterfly

/-! Lane-wise addition, subtraction and multiplication for the wide
forward transform layers. The first layer uses an ordinary product. -/

namespace MLKEM.Equivalence.Libcrux.Transform
open Models.Gaudi Equivalence.Statements Models.Libcrux Aeneas Aeneas.Std WP Portable

abbrev Values := Nat → Coeff
def Block (n : Nat) (f : Values) := Lanes (fun j => Bounded n (f j))

variable {m n : Nat} {f g : Values} {a b : PV}

theorem firstFactor (h : Block 3 f a) :
    ops.multiply_by_constant a (-1600)#i16
      ⦃ r => Block 4800 (fun j => f j * (-1600)) r ⦄ := by
  refine mapLanes _ _ a h (fun i r x => do
    let u ← Array.index_usize x.elements i
    let z ← u * (-1600)#i16
    let v ← Array.update x.elements i z
    .ok (.cont (r, ⟨v⟩))) ?_
  intro i r x hi hp
  step as ⟨u, hu⟩
  rw [getElem!_pos x.elements.val i.val (by scalar_tac), ← hu] at hp
  obtain ⟨lo, up, he⟩ := hp
  step as ⟨z, hz⟩
  step as ⟨v, hv⟩
  subst v
  refine ⟨_, rfl, Portable.updated x i hi z _ ?_⟩
  refine ⟨by omega, by omega, ?_⟩
  rw [hz, Int.cast_mul, he]
  simp

theorem multiply {z : Coeff} {c : I16} (h : Block n f a) (hc : Twiddle z c) :
    ops.montgomery_multiply_by_constant a c
      ⦃ r => Block 3328 (fun j => f j*z) r ⦄ := by
  change Aeneas.Std.bind (Result.ok c) (vector.portable.arithmetic.montgomery_multiply_by_constant a)
    ⦃ r => Block 3328 (fun j => f j*z) r ⦄
  rw [bind_ok]
  refine mapLanes _ _ a h (fun i r x => do
    let u ← Array.index_usize x.elements i
    let t ← vector.portable.arithmetic.montgomery_multiply_fe_by_fer u c
    let v ← Array.update x.elements i t
    .ok (.cont (r, ⟨v⟩))) ?_
  intro i r x hi hp
  step as ⟨u, hu⟩
  rw [getElem!_pos x.elements.val i.val (by scalar_tac), ← hu] at hp
  step with Reduction.twiddle u c hc.1 hc.2.1 z hc.2.2 as ⟨t, lo, up, eq⟩
  step as ⟨v, hv⟩
  subst v
  refine ⟨_, rfl, Portable.updated x i hi t _ ?_⟩
  exact ⟨lo, up, by rw [eq, hp.2.2]⟩

theorem add (ha : Block m f a) (hb : Block n g b) (bound : m+n ≤ 32767) :
    ops.add a b ⦃ r => Block (m+n) (fun j => f j + g j) r ⦄ := by
  apply mapLanes _ _ a ha (fun i r x => do
    let u ← Array.index_usize b.elements i
    let w ← Array.index_usize x.elements i
    let t ← w + u
    let v ← Array.update x.elements i t
    .ok (.cont (r, ⟨v⟩)))
  intro i r x hi hp
  step as ⟨u, hu⟩
  step as ⟨w, hw⟩
  have hq := hb i.val hi
  rw [getElem!_pos b.elements.val i.val (by scalar_tac), ← hu] at hq
  rw [getElem!_pos x.elements.val i.val (by scalar_tac), ← hw] at hp
  obtain ⟨lo, up, he⟩ := hp
  obtain ⟨lo', up', he'⟩ := hq
  step as ⟨t, ht⟩
  step as ⟨v, hv⟩
  subst v
  refine ⟨_, rfl, Portable.updated x i hi t _ ?_⟩
  exact ⟨by omega, by omega, by rw [ht, Int.cast_add, he, he']⟩

theorem sub (ha : Block m f a) (hb : Block n g b) (bound : m+n ≤ 32767) :
    ops.sub a b ⦃ r => Block (m+n) (fun j => f j - g j) r ⦄ := by
  apply mapLanes _ _ a ha (fun i r x => do
    let u ← Array.index_usize b.elements i
    let w ← Array.index_usize x.elements i
    let t ← w - u
    let v ← Array.update x.elements i t
    .ok (.cont (r, ⟨v⟩)))
  intro i r x hi hp
  step as ⟨u, hu⟩
  step as ⟨w, hw⟩
  have hq := hb i.val hi
  rw [getElem!_pos b.elements.val i.val (by scalar_tac), ← hu] at hq
  rw [getElem!_pos x.elements.val i.val (by scalar_tac), ← hw] at hp
  obtain ⟨lo, up, he⟩ := hp
  obtain ⟨lo', up', he'⟩ := hq
  step as ⟨t, ht⟩
  step as ⟨v, hv⟩
  subst v
  refine ⟨_, rfl, Portable.updated x i hi t _ ?_⟩
  exact ⟨by omega, by omega, by rw [ht, Int.cast_sub, he, he']⟩

theorem acrossBlocks {z : Coeff} {c : I16} (ha : Block n f a) (hb : Block n g b)
    (bound : n+3328 ≤ 32767) (hc : Twiddle z c) :
    ntt.ntt_layer_int_vec_step ops a b c ⦃ r =>
      Block (n+3328) (fun j => f j + g j*z) r.1 ∧
      Block (n+3328) (fun j => f j - g j*z) r.2 ⦄ := by
  unfold ntt.ntt_layer_int_vec_step
  step with multiply hb hc as ⟨t, ht⟩
  step with sub ha ht bound as ⟨y, hy⟩
  step with add ha ht bound as ⟨x, hx⟩
  exact ⟨hx, hy⟩

end MLKEM.Equivalence.Libcrux.Transform
