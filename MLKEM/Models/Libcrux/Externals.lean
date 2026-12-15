import Aeneas

/-! Functional models for external operations absent from the pinned Lean
backend. Array traversals thread Rust's FnMut state in index order. -/

namespace MLKEM.Models.Libcrux.Externals
open Aeneas Aeneas.Std Result

/-- Rust checks the slice length before calling element equality. -/
def equal {T U : Type} (cmp : core.cmp.PartialEq T U) (xs : List T) (ys : List U) :
    Result Bool :=
  if xs.length = ys.length then go xs ys else ok false
where
  go : List T → List U → Result Bool
    | [], [] => ok true
    | x :: xs, y :: ys => do
        let same ← cmp.eq x y
        if same then go xs ys else ok false
    | _, _ => ok false

theorem equal_of_length_ne {T U : Type} (cmp : core.cmp.PartialEq T U)
    {xs : List T} {ys : List U} (h : xs.length ≠ ys.length) :
    equal cmp xs ys = ok false := by
  simp [equal, h]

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

/-- For the portable scalar types, this models the values produced by Rust's volatile zero writes. -/
def clear {T : Type} {n : Usize} (zeroize : T → Result T) (xs : Array T n) :
    Result (Array T n) := do
  let result ← xs.val.mapM zeroize
  intoArray n result

theorem clear_const {T : Type} {n : Usize} (z : T) (xs : Array T n) :
    clear (fun _ => ok z) xs = ok (Array.repeat n z) := by
  have h : xs.val.mapM (fun _ => ok z) = ok (List.replicate n.val z) := by
    simpa only [pure, List.map_const', xs.property] using
      (List.mapM_pure (m := Result) (l := xs.val) (f := fun _ => z))
  simp only [clear, h, bind_tc_ok, intoArray, List.length_replicate]
  rfl

end MLKEM.Models.Libcrux.Externals
