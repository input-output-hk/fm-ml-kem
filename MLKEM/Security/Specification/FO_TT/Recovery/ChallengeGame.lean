import MLKEM.Security.Specification.FO_TT.Reencryption.ReencryptBound
import MLKEM.Security.Specification.FO_TT.Match.SpreadOracle

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))



/-! FO_TT.ec 1751–1788. G3 uses independent challenge coins and
compares the two games until the challenge enters the adversary's map. -/
module G3 using (A : PKEROM.PCVA_ADV) {
  proc main () : Bool {
    var m' : Option plaintext, b : Bool;
    _ <- call RO.RO.init ();
    O_AdvOW.pk.intoGlobal, PKEROM.OW_PCVA.sk.intoGlobal <- call TT(RO.RO.asRO).kg ();
    Gm.m <$ dplaintext;
    Gm.r <$ randd;
    PKEROM.OW_PCVA.cc <- enc $Gm.r $O_AdvOW.pk $Gm.m;
    _ <- call CountInit.init ();
    m' <- call A(AdvH,AdvV).find ($O_AdvOW.pk,$PKEROM.OW_PCVA.cc);
    b <- decide (dec ($PKEROM.OW_PCVA.sk).2 $PKEROM.OW_PCVA.cc = $m' ∧ some $Gm.m = $m');
    return $b
  };
}

theorem RO_in :
    phoare[ RO.RO.get : FMap.dom §RO.RO.m §Gm.m ==> FMap.dom §RO.RO.m §Gm.m ] = 1 := by
  -- EC: conseq (: true ==> true: = 1%r) (: Gm.m \in RO.RO.m ==> Gm.m \in RO.RO.m) => //.
  -- EC: + by proc; inline *; auto => />; smt(get_setE). by islossless.
  phoare_conseq RO_get_ll (by hoare_proc; ec_auto; ec_prep; grind [FMap.mem_set])

/-- incl plus covered expresses equality away from the hidden challenge,
which is absent on the right while the invariant is needed. -/
theorem G2_G3_H :
    equiv[ H(RO.RO.asRO).get (x) ~ RO.RO.asRO.get (x) :
      ¬ FMap.dom §RO.RO.m{2} §Gm.m{2} ∧ ={arg} ∧ ={Gm.m, PKEROM.OW_PCVA.cc} ∧
        incl §RO.RO.m{2} §RO.RO.m{1} ∧
        covered §Gm.m{2} §RO.RO.m{2} §RO.RO.m{1} ∧
        (§PKEROM.OW_PCVA.sk{1}).1 = §O_AdvOW.pk{2} ∧ §RO.RO.m{2} = §Gm.log{1} ==>
      (¬ FMap.dom §RO.RO.m{2} §Gm.m{2} → ={res} ∧ ={Gm.m, PKEROM.OW_PCVA.cc} ∧
        incl §RO.RO.m{2} §RO.RO.m{1} ∧
        covered §Gm.m{2} §RO.RO.m{2} §RO.RO.m{1} ∧
        (§PKEROM.OW_PCVA.sk{1}).1 = §O_AdvOW.pk{2} ∧ §RO.RO.m{2} = §Gm.log{1}) ] := by
  -- EC: proc; inline *; wp; sp; if{1}; auto => /> ...
  module_norm
  equiv_proc; stmt_inline*; stmt_if{1}
  · ec_auto; ec_prep
    unfold covered incl at *
    grind [oget,FMap.get_setE,FMap.mem_set,FMap.domE]
  · ec_auto; ec_prep
    refine ⟨(is_lossless_iff_expected _).mp randd_ll, ?_⟩
    unfold covered incl at *
    grind [oget,FMap.get_setE,FMap.mem_set,FMap.domE]

@[fp_bound] theorem fvP_AdvH : FVP.fvP AdvH ≤
    CountO.c_h.footprint ⊔ RO.RO.m.footprint := by
  fp_module (Lens.pair CountO.c_h RO.RO.m)

@[fp_bound] theorem fvP_AdvV : FVP.fvP AdvV ≤
    CountO.c_cvo.footprint ⊔ (CountO.c_pco.footprint ⊔
      (O_AdvOW.pk.footprint ⊔ (PKEROM.OW_PCVA.cc.footprint ⊔ RO.RO.m.footprint))) := by
  fp_module (Lens.pair CountO.c_cvo (Lens.pair CountO.c_pco
    (Lens.pair O_AdvOW.pk (Lens.pair PKEROM.OW_PCVA.cc RO.RO.m))))

end MLKEM.Security.Specification.FO_TT
