import MLKEM.Models.Gaudi.Algebra

namespace MLKEM.Security.Specification.Rq
open Models.Gaudi

-- EC: Rq.ec, (&*), reduction modulo X^256 + 1.
def mul (a b : Poly) : Poly :=
  Vector.ofFn fun i => (List.range 256).foldr (fun j acc =>
    if j ≤ i.val then acc + a.getD j 0 * b.getD (i.val - j) 0
    else acc - a.getD j 0 * b.getD (256 + i.val - j) 0) 0

end MLKEM.Security.Specification.Rq
