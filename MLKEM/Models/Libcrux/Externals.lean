import Aeneas

/-! Functional models for external operations absent from the pinned Lean
backend. Array traversals thread Rust's FnMut state in index order. -/

namespace MLKEM.Models.Libcrux.Externals
open Aeneas Aeneas.Std Result

def equal {T U : Type} (cmp : core.cmp.PartialEq T U) :
    List T → List U → Result Bool
  | [], [] => ok true
  | x :: xs, y :: ys => do
      let same ← cmp.eq x y
      if same then equal cmp xs ys else ok false
  | _, _ => ok false

def intoArray {T : Type} (n : Usize) (xs : List T) : Result (Array T n) :=
  if h : xs.length = n.val then ok ⟨xs, h⟩ else fail .panic

def mapMut {T U F : Type} (f : core.ops.function.FnMut F T U) (state : F) :
    List T → Result (List U)
  | [] => ok []
  | x :: xs => do
      let (y, next) ← f.call_mut state x
      let ys ← mapMut f next xs
      ok (y :: ys)

def fromFn {T F : Type} (n : Usize) (f : core.ops.function.FnMut F Usize T)
    (state : F) : Result (Array T n) := do
  let indices := List.ofFn (fun (i : Fin n.val) =>
    Usize.ofNatCore i.val (Nat.lt_trans i.isLt n.hmax))
  let result ← mapMut f state indices
  intoArray n result

def arrayMap {T U F : Type} {n : Usize} (f : core.ops.function.FnMut F T U)
    (xs : Array T n) (state : F) : Result (Array U n) := do
  let result ← mapMut f state xs.val
  intoArray n result

def clear {T : Type} {n : Usize} (zeroize : T → Result T) (xs : Array T n) :
    Result (Array T n) := do
  let result ← xs.val.mapM zeroize
  intoArray n result

end MLKEM.Models.Libcrux.Externals
