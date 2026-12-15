import Zswap.Security.Specification.Algebra.NTTProduct
import Zswap.Security.Specification.Experiments.Challenges

/-! Correctness.ec, nttZero, comm_nttv_add, comm_ntt_dotp and
comm_nttv_mmul. Work directly on the concrete coefficient vectors. -/

namespace Zswap.Security.Specification.Rq
open Models.Gaudi Formosa

theorem nttZero : ntt zeroPoly = zeroPoly := by
  apply Vector.ext
  intro i hi
  rw [ntt, Vector.getElem_ofFn, sum128_eq]
  have z : zeroPoly[i] = 0 := by simp [zeroPoly]
  rw [z]
  apply Finset.sum_eq_zero
  intro j hj
  have := Finset.mem_range.mp hj
  rw [at_index _ _ (by omega)]
  simp [zeroPoly]

theorem add_comm_ntt (a b : Poly) : ntt (polyAdd a b) = polyAdd (ntt a) (ntt b) := by
  apply Vector.ext
  intro i hi
  simp only [ntt, polyAdd, Vector.getElem_zipWith, Vector.getElem_ofFn, sum128_eq,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  have h : 2*j+i%2 < 256 := by omega
  simp only [at_index _ _ h, Vector.getElem_zipWith, add_mul]

theorem sub_comm_ntt (a b : Poly) : ntt (sub a b) = sub (ntt a) (ntt b) := by
  rw [sub, add_comm_ntt, sub]
  apply congrArg (polyAdd (ntt a))
  apply Vector.ext
  intro i hi
  simp only [ntt, polyNeg, Vector.getElem_map, Vector.getElem_ofFn, sum128_eq,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have := Finset.mem_range.mp hj
  have h : 2*j+i%2 < 256 := by omega
  simp only [at_index _ _ h, Vector.getElem_map, neg_mul]

variable [Params]

theorem nttvK (p : PolyVec) : nttv (invnttv p) = p := by
  apply Vector.ext
  intro i hi
  simp [nttv, invnttv, nttK]

theorem invnttvK (p : PolyVec) : invnttv (nttv p) = p := by
  apply Vector.ext
  intro i hi
  simp [nttv, invnttv, invnttK]

theorem comm_nttv_add (v w : PolyVec) : nttv (vecAdd v w) = vecAdd (nttv v) (nttv w) := by
  apply Vector.ext
  intro i hi
  simp [nttv, vecAdd, add_comm_ntt]

omit [Params] in
theorem ntt_big (xs : List Poly) :
    ntt (xs.foldr polyAdd zeroPoly) = (xs.map ntt).foldr polyAdd zeroPoly := by
  induction xs with
  | nil => exact nttZero
  | cons x xs ih => simp only [List.foldr_cons, List.map_cons, add_comm_ntt, ih]

theorem comm_ntt_dotp (v w : PolyVec) : ntt (dot v w) = nttDotp (nttv v) (nttv w) := by
  have h : (Vector.zipWith mul v w).map ntt =
      Vector.zipWith basemul (nttv v) (nttv w) := by
    apply Vector.ext
    intro i hi
    simp [nttv, mul_comm_ntt]
  rw [dot, ntt_big, ← Vector.toList_map, h, nttDotp]

theorem comm_nttv_mmul (a : PolyMat) (v : PolyVec) :
    nttv (mv a v) = nttMmul (a.map nttv) (nttv v) := by
  apply Vector.ext
  intro i hi
  simp [mv, nttMmul, nttv, comm_ntt_dotp]

end Zswap.Security.Specification.Rq
