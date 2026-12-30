import MLKEM.Security.Specification.Instantiation.Generators.MLKEMGeneratorBounds

/-! Pair the independent key samples in the order used in the
generic key-generation distribution. -/
set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi
open scoped Classical

variable [p : Models.Gaudi.Params] [Keccak]

module Packed using (T : Trial) {
  proc splitKG () : Bool {
    var rho : Seed, s : PolyVec, e : PolyVec, coins : Seed, b : Bool;
    coins <$ srand;
    rho <$ srand;
    s <$ shortVec;
    e <$ shortVec;
    b <- call T.test (($rho,$s,$e), prgEnc $coins);
    return $b
  };
  proc pair () : Bool {
    var rho : Seed, se : PolyVec × PolyVec, coins : Seed, b : Bool;
    coins <$ srand;
    rho <$ srand;
    se <$ dprod shortVec shortVec;
    b <- call T.test (($rho,$se), prgEnc $coins);
    return $b
  };
  proc mid () : Bool {
    var x : KGOut, coins : Seed, b : Bool;
    coins <$ srand;
    x <$ dprod srand (dprod shortVec shortVec);
    b <- call T.test ($x, prgEnc $coins);
    return $b
  };
}

declare module T <: Trial {-Noise.RF.m,-Noise.PRF.k}

theorem packed_mid (mem : VariableAssignment) :
    Pr[ Trials(T).mid () @ &mem : §res ] =
    Pr[ Packed(T).mid () @ &mem : §res ] := by
  trans Pr[ Packed(T).splitKG () @ &mem : §res ]
  · byequiv; equiv_proc; stmt_inline*
    stmt_swap{1} 8 -7
    equiv_call (_ : True); stmt_wp
    equiv_rnd; stmt_wp; equiv_rnd; stmt_wp; equiv_rnd Prod.fst; equiv_auto; ec_prep
    exact ⟨dRO_fst, by grind⟩
  trans Pr[ Packed(T).pair () @ &mem : §res ]
  · byequiv; equiv_proc
    equiv_call (_ : True)
    equiv_rnd_dprod; equiv_auto; ec_progress
  · byequiv; equiv_proc
    equiv_call (_ : True)
    equiv_rnd_dprod; equiv_auto; ec_progress

def liftKG (x : KGOut) := (x.1, poly2alg x.2.1, poly2alg x.2.2)

theorem kg_law :
    MLWE_PKE_Hash.prg_kg_ideal mlwe =
      (dprod srand (dprod shortVec shortVec) >>= fun x => pure (liftKG x)) := by
  apply SubProbability.ext_of_expected
  intro F
  have hs : MLWE_PKE_Hash.dseed mlwe = srand := rfl
  simp only [MLWE_PKE_Hash.prg_kg_ideal, dprod, short_law, hs, liftKG,
    SubProbability.expected_bind, expected_pure]

end MLKEM.Security.Specification.Formosa
