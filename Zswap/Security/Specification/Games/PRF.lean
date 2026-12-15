import GaudisCrypt.Lib.EC.PROM
import Zswap.Security.Specification.Games.KEM

/-! EasyCrypt PRF.eca. A distinguisher gets the evaluation procedure.
The game alone initializes the oracle. -/

set_option ec.strict true
namespace Zswap.Security.Specification.PRFGames
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {D R : Type}

moduletype Oracle {
  proc init () -> Unit;
  proc f (x : D) -> R;
}

moduletype PRF_Oracles {
  proc f (x : D) -> R;
}

module_subtype (@Oracle D R) <: (PRF_Oracles (D := D) (R := R))

moduletype Test {
  proc distinguish () -> Bool;
}

abbrev Distinguisher := (PRF_Oracles (D := D) (R := R)) →ₘ Test

module IND using (O : @Oracle D R, A : @Distinguisher D R) {
  proc main () : Bool {
    var b : Bool;
    _ <- call O.init ();
    b <- call A(O).distinguish ();
    return $b
  };
}

variable {K : Type} [Inhabited D] [Inhabited R] [Inhabited K]

theory_params where
  dR : D → SubProbability R
  dR_ll : ∀ x, is_lossless (dR x)
  dK : SubProbability K
  dK_ll : is_lossless dK
  F : K → D → R

module_var RF.m : FMap D R

module RF : (@Oracle D R) {
  proc init () : Unit {
    RF.m <- (FMap.empty : FMap D R);
    return ()
  };
  proc f (x : D) : R {
    var r : R;
    if (¬ FMap.dom $RF.m $x) {
      r <$ dR $x;
      RF.m <- FMap.set $RF.m $x $r;
    }
    return oget (FMap.get $RF.m $x)
  };
}

module_var PRF.k : K

module PRF : (@Oracle D R) {
  proc init () : Unit {
    PRF.k <$ dK;
    return ()
  };
  proc f (x : D) : R {
    return F $PRF.k $x
  };
}

attribute [local ec_random] dK_ll

theorem RF_f_ll : islossless RF.f := by
  phoare_proc; stmt_if <;> phoare_auto
  exact fun _ x _ => dR_ll x

theorem PRF_init_ll : islossless PRF.init := by islossless

end Zswap.Security.Specification.PRFGames
