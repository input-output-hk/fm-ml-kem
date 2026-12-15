import Zswap.Security.Specification.FO_TT.Match.SpreadHybrid

set_option ec.strict true
namespace Zswap.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))



/-! FO_TT.ec 1538–1625. Cache the pure search result in f, as in the
source's let bindings. The oracle reports an encryption match even if
the decryption check fails. The failure witness is retained in bad_corr. -/
module G2_O using (O : Hash) : PKEROM.VA_ORC {
  proc cvo (c : ciphertext) : Bool {
    var rv : Bool, m' : Option plaintext, f : Option (plaintext × randomness);
    rv <- false;
    if ($c ≠ $PKEROM.OW_PCVA.cc) {
      m' <- dec ($PKEROM.OW_PCVA.sk).2 $c;
      f <- FO_TT.find (fun m r => decide ($c = enc r ($PKEROM.OW_PCVA.sk).1 m)) $Gm.log;
      rv <- decide ($f ≠ none);
      if ($m' ≠ none) {
        if (FMap.dom $Gm.log (@oget plaintext _ $m')) {
          Gm.bad_corr <- if $f ≠ none ∧ (oget $f).1 ≠ oget $m' then some (oget $f).1 else $Gm.bad_corr;
        } else {
          if (@oget plaintext _ $m' = $Gm.m) {
            Gm.bad_corr <- if $f ≠ none ∧ (oget $f).1 ≠ oget $m' then some (oget $f).1 else $Gm.bad_corr;
          } else {
            Gm.bad_corr <- if $f ≠ none then some (oget $f).1 else $Gm.bad_corr;
          }
        }
      } else {
        Gm.bad_corr <- if $f ≠ none then some (oget $f).1 else $Gm.bad_corr;
      }
    }
    return $rv
  };
  proc pco (m : plaintext, c : ciphertext) : Bool {
    var m' : Option plaintext, r : randomness, c' : ciphertext;
    m' <- dec ($PKEROM.OW_PCVA.sk).2 $c;
    r <- call H(O).get ($m);
    c' <- enc $r ($PKEROM.OW_PCVA.sk).1 $m;
    Gm.bad_corr <- if $c = $c' ∧ $m' ≠ some $m then some $m else $Gm.bad_corr;
    return decide ($c = $c')
  };
}

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0}


module G2 {
  proc main () : Bool {
    var pk : pkey, m' : Option plaintext, b : Bool;
    _ <- call RO.RO.init ();
    Gm.log <- FMap.empty;
    Gm.bad_corr <- none;
    pk, PKEROM.OW_PCVA.sk.intoGlobal <- call TT(RO.RO.asRO).kg ();
    Gm.m <$ dplaintext;
    Gm.r <- call RO.RO.get ($Gm.m);
    PKEROM.OW_PCVA.cc <- enc $Gm.r $pk $Gm.m;
    _ <- call CountInit.init ();
    m' <- call A(CountH(H(RO.RO.asRO)),CountO(G2_O(RO.RO.asRO))).find ($pk,$PKEROM.OW_PCVA.cc);
    b <- decide (dec ($PKEROM.OW_PCVA.sk).2 $PKEROM.OW_PCVA.cc = $m' ∧ some $Gm.m = $m');
    Gm.bad_corr <- if dec ($PKEROM.OW_PCVA.sk).2 $PKEROM.OW_PCVA.cc = $m' ∧ some $Gm.m ≠ $m'
      then some $Gm.m else $Gm.bad_corr;
    return $b
  };
}

end

theorem G1_G2_RO :
    equiv[ G0.RO(Orclb).get (x) ~ RO.RO.asRO.get (x) :
      ={arg, RO.RO.m} ==> ={res, RO.RO.m} ] := by
  -- EC: proc; inline{1} 1; rcondf{1} 2; 1: by auto.
  module_norm
  equiv_proc; stmt_inline*
  stmt_rcondf{1} 2
  · intro σ; ec_auto
  ec_auto; ec_prep; simp [oget]

theorem G1_G2_H :
    equiv[ H(G0.RO(Orclb)).get (x) ~ H(RO.RO.asRO).get (x) :
      ={arg, RO.RO.m, Gm.log} ==> ={res, RO.RO.m, Gm.log} ] := by
  -- EC: by proc; if => //; wp; call G1_G2_RO.
  equiv_proc; stmt_if
  · ec_auto
  · stmt_wp; equiv_call G1_G2_RO; ec_auto
  · ec_auto

end Zswap.Security.Specification.FO_TT
