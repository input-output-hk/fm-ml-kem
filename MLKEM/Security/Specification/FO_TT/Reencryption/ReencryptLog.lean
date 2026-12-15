import MLKEM.Security.Specification.FO_TT.Reencryption.ReencryptGames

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



/-! FO_TT.ec 1665–1708. A marked plaintext witnesses a failure
using the coins stored for it by the random oracle. -/
section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0}


module AdvCorr using (O : Hash) : (PKE.CORR_ADV (pkey := pkey) (skey := pkey × skey)
    (plaintext := plaintext)) {
  proc find (pk : pkey, sk : pkey × skey) : plaintext {
    var m' : Option plaintext;
    PKEROM.OW_PCVA.sk <- $sk;
    Gm.log <- FMap.empty;
    Gm.bad_corr <- none;
    Gm.m <$ dplaintext;
    Gm.r <- call O.get ($Gm.m);
    PKEROM.OW_PCVA.cc <- enc $Gm.r $pk $Gm.m;
    _ <- call CountInit.init ();
    m' <- call A(CountH(H(O)),CountO(G2_O(O))).find ($pk,$PKEROM.OW_PCVA.cc);
    Gm.bad_corr <- if dec ($sk).2 $PKEROM.OW_PCVA.cc = $m' ∧ some $Gm.m ≠ $m'
      then some $Gm.m else $Gm.bad_corr;
    return oget $Gm.bad_corr
  };
}

noncomputable example : PKEROM.CORR_ADV := AdvCorr
end

def inv_G2_corr (log ro : FMap plaintext randomness) (sk : pkey × skey)
    (bad : Option plaintext) (gm : plaintext) (gr : randomness) : Prop :=
  incl log ro ∧ FMap.get ro gm = some gr ∧
    (∀ m, bad = some m → ∃ r, FMap.get ro m = some r ∧ dec sk.2 (enc r sk.1 m) ≠ some m)

theorem G2_corr_H (m : plaintext) :
    equiv[ H(RO.RO.asRO).get (x) ~ H(RO.RO.asRO).get (x) :
      ={arg} ∧ §x{2} = m ∧
      ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2} ==>
      ={res} ∧ ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      FMap.get §RO.RO.m{2} m = some §res{2} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2} ] := by
  -- EC: proc; if => //; 2: by skip => /> /#.
  equiv_proc; stmt_if
  · ec_auto
  · stmt_inline*; ec_auto; ec_prep
    unfold inv_G2_corr incl at *
    split
    · grind [oget,FMap.get_setE,FMap.mem_set,FMap.domE]
    · rename_i h
      have := FMap.get_some RO_m₂ x₂ (not_not.mp h)
      grind [oget,FMap.get_setE,FMap.mem_set,FMap.domE]
  · ec_auto; ec_prep
    unfold inv_G2_corr incl at *
    rename_i h fresh
    exact ⟨(h.1 x₂ (not_not.mp fresh)).symm.trans (FMap.get_some _ _ (not_not.mp fresh)), h⟩

end MLKEM.Security.Specification.FO_TT
