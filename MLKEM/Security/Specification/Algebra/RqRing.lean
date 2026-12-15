import MLKEM.Security.Specification.Algebra.NTTVector

/-! Rq.ec, poly2polyr and polyr2poly. Use the product of the 128
quadratic factors as the commutative ring for the MLWE clone. The
isomorphism for coefficient arrays is constructive in both directions. -/

namespace MLKEM.Security.Specification.Rq
open Models.Gaudi Formosa

abbrev AlgR := (i : Fin 128) → Factor i.val

def poly2polyr (a : Poly) : AlgR := fun i => pairAt (ntt a) i.val

def components (x : AlgR) : Poly :=
  Vector.ofFn fun i =>
    let j : Fin 128 := ⟨i.val / 2, by omega⟩
    if i.val % 2 = 0 then (x j).re else (x j).im

def polyr2poly (x : AlgR) : Poly := invntt (components x)

theorem components_pair (x : AlgR) (i : Fin 128) : pairAt (components x) i.val = x i := by
  rw [pairAt, at_index _ _ (by omega), at_index _ _ (by omega), components,
    Vector.getElem_ofFn, Vector.getElem_ofFn]
  have h0 : (⟨(2*i.val)/2, by omega⟩ : Fin 128) = i := Fin.ext (by dsimp; omega)
  have h1 : (⟨(2*i.val+1)/2, by omega⟩ : Fin 128) = i := Fin.ext (by dsimp; omega)
  simp only [show 2*i.val%2 = 0 by omega, show (2*i.val+1)%2 = 1 by omega, if_true, Nat.one_ne_zero, if_false]
  ext
  · exact congrArg (fun j => (x j).re) h0
  · exact congrArg (fun j => (x j).im) h1

theorem poly2polyrK (a : Poly) : polyr2poly (poly2polyr a) = a := by
  have he : components (poly2polyr a) = ntt a := by
    apply pair_ext
    intro i hi
    exact components_pair (poly2polyr a) ⟨i,hi⟩
  rw [polyr2poly, he, invnttK]

theorem polyr2polyK (x : AlgR) : poly2polyr (polyr2poly x) = x := by
  funext i
  rw [poly2polyr, polyr2poly, nttK, components_pair]

def coeffEquiv : Poly ≃ AlgR := ⟨poly2polyr, polyr2poly, poly2polyrK, polyr2polyK⟩

theorem mulE (a b : Poly) : poly2polyr (mul a b) = poly2polyr a * poly2polyr b := by
  funext i
  rw [poly2polyr, mul_comm_ntt, pair_mul _ _ _ i.isLt]
  rfl

theorem addE (a b : Poly) : poly2polyr (polyAdd a b) = poly2polyr a + poly2polyr b := by
  funext i
  rw [poly2polyr, add_comm_ntt, pairAt, at_index _ _ (by omega), at_index _ _ (by omega),
    polyAdd, Vector.getElem_zipWith, Vector.getElem_zipWith, Pi.add_apply]
  simp only [poly2polyr, pairAt, at_index _ _ (show 2*i.val < 256 by omega),
    at_index _ _ (show 2*i.val+1 < 256 by omega)]
  rfl

theorem subE (a b : Poly) : poly2polyr (sub a b) = poly2polyr a - poly2polyr b := by
  funext i
  rw [poly2polyr, sub_comm_ntt, pairAt, at_index _ _ (by omega), at_index _ _ (by omega),
    sub, polyAdd, Vector.getElem_zipWith, Vector.getElem_zipWith, polyNeg,
    Vector.getElem_map, Vector.getElem_map, Pi.sub_apply, sub_eq_add_neg]
  simp only [poly2polyr, pairAt, at_index _ _ (show 2*i.val < 256 by omega),
    at_index _ _ (show 2*i.val+1 < 256 by omega)]
  rfl

theorem zeroE : poly2polyr zeroPoly = 0 := by
  funext i
  rw [poly2polyr, nttZero, pairAt, at_index _ _ (by omega), at_index _ _ (by omega)]
  simp only [zeroPoly, Vector.getElem_replicate]
  rfl

theorem mul_lift (a b : Poly) : mul a b = polyr2poly (poly2polyr a * poly2polyr b) := by
  rw [← mulE, poly2polyrK]

theorem add_lift (a b : Poly) : polyAdd a b = polyr2poly (poly2polyr a + poly2polyr b) := by
  rw [← addE, poly2polyrK]

theorem sub_lift (a b : Poly) : sub a b = polyr2poly (poly2polyr a - poly2polyr b) := by
  rw [← subE, poly2polyrK]

end MLKEM.Security.Specification.Rq
