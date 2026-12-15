import Zswap.Security.Specification.Algebra.RqRing

/-! MLKEMSecurity.ec, poly2alg, alg2poly and poly2almat. -/

namespace Zswap.Security.Specification.Rq
open Models.Gaudi Formosa
open scoped Matrix

variable [Params]
abbrev V := MLWE.Vec kvec AlgR
abbrev M := MLWE.Mat kvec AlgR

def poly2alg (v : PolyVec) : V := fun i => poly2polyr v[i.val]
def alg2poly (v : V) : PolyVec := Vector.ofFn fun i => polyr2poly (v i)
def poly2almat (a : PolyMat) : M := fun i => poly2alg a[i.val]

theorem poly2algK (v : PolyVec) : alg2poly (poly2alg v) = v := by
  apply Vector.ext
  intro i hi
  simp [alg2poly, poly2alg, poly2polyrK]

theorem alg2polyK (v : V) : poly2alg (alg2poly v) = v := by
  funext i
  simp [poly2alg, alg2poly, polyr2polyK]

def vecEquiv : PolyVec ≃ V := ⟨poly2alg, alg2poly, poly2algK, alg2polyK⟩

theorem poly2alg_add (v w : PolyVec) :
    poly2alg (vecAdd v w) = poly2alg v + poly2alg w := by
  funext i
  simp only [poly2alg, vecAdd, Vector.getElem_zipWith, addE, Pi.add_apply]

theorem poly2almat_trmx (a : PolyMat) :
    poly2almat (transpose a) = (poly2almat a)ᵀ := by
  funext i j
  simp [poly2almat, poly2alg, transpose]

omit [Params] in
theorem poly2polyr_sum (xs : List Poly) :
    poly2polyr (xs.foldr polyAdd zeroPoly) = (xs.map poly2polyr).sum := by
  induction xs with
  | nil => exact zeroE
  | cons x xs ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, addE, ih]

theorem poly2alg_dot (a b : PolyVec) :
    poly2polyr (dot a b) = poly2alg a ⬝ᵥ poly2alg b := by
  have he : (Vector.zipWith mul a b).map poly2polyr =
      Vector.ofFn (fun i : Fin kvec => poly2alg a i * poly2alg b i) := by
    apply Vector.ext
    intro i hi
    simp [poly2alg, mulE]
  rw [dot, poly2polyr_sum, ← Vector.toList_map, he, Vector.toList_ofFn, List.sum_ofFn]
  rfl

theorem poly2alg_mmul (a : PolyMat) (v : PolyVec) :
    poly2alg (mv a v) = poly2almat a *ᵥ poly2alg v := by
  funext i
  rw [poly2alg, mv, Vector.getElem_map, poly2alg_dot]
  rfl

end Zswap.Security.Specification.Rq
