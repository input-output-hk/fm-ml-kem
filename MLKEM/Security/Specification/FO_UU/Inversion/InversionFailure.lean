import MLKEM.Security.Specification.FO_UU.Simulation.FailureGuess
import MLKEM.Security.Specification.FO_UU.IndependentKey.IndependentGame
import GaudisCrypt.Logic.ECEcallEquiv

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu}

/- FO_UU.ec 638–673. Find the first incorrect decryption in game 3. -/
module BUUCI using (H : T.Hash) : (PKE.CORR_ADV (pkey := pkey)
    (skey := pkey × skey) (plaintext := plaintext)) {
  proc find (pk : pkey, sk : pkey × skey) : plaintext {
    var k1 : key, k2 : key, r : randomness, cm : ciphertext, b : Bool, b' : Bool;
    H1.bad <- false;
    H2.merr <- none;
    H2.invert <- false;
    _ <- call J.RF.init ();
    _ <- call RO2.RO.init ();
    UU2.lD <- [];
    KEMROMx2.CCA.cstar <- none;
    KEMROMx2.CCA.sk <- ($sk, default);
    k1 <$ dkey;
    k2 <$ dkey;
    b <$ dbool;
    H2.mtgt <$ dplaintext;
    r <- call H.get ($H2.mtgt);
    cm <- enc $r $pk $H2.mtgt;
    H1.bad <- if dec ($KEMROMx2.CCA.sk).1.2 $cm ≠ some $H2.mtgt then true else $H1.bad;
    H2.merr <- if $H2.merr = none ∧ $H1.bad then some $H2.mtgt else $H2.merr;
    UU2.lD <- ($cm,default) :: $UU2.lD;
    KEMROMx2.CCA.cstar <- some $cm;
    _ <- call CountInit.init ();
    b' <- call A(Counted(H2B(H)), KEMROMx2.CCA.O(Counted(H2B(H)),UU2)).guess
      ($pk, $cm, if $b then $k1 else $k2);
    return oget $H2.merr
  };
}

variable [Countable ciphertext]

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

-- EC: proc;inline*;wp;rnd{1};wp.
-- Relate the eager table loop before coupling the five samples.
set_option maxHeartbeats 600000 in
set_option maxRecDepth 4096 in
theorem bound_bad2 (mem : VariableAssignment) :
    Pr[ Gm3(H2(FunRO),UU2,A).main () @ &mem : §H1.bad ] ≤
    Pr[ T.PKEROM.Correctness_Adv(FunRO,T.TT,BUUCI).main () @ &mem : §res ] := by
  byequiv
  equiv_proc; stmt_inline*; stmt_wp; equiv_rnd{1}
  equiv_ecall (failure_guess §sk{2})
  stmt_wp; equiv_rnd; equiv_rnd; equiv_rnd; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp
  equiv_while (={l,m0} ∧ ={glob A} ∧ ¬ §H1.bad{1} ∧ §H2.merr{1} = none ∧
    ¬ §H2.invert{1} ∧ §J.RF.m{1} = FMap.empty)
  · ec_auto; ec_progress
  ec_auto; intros
  have hb := (is_lossless_iff_expected _).mp dbool_ll
  constructor
  · grind
  intros
  constructor
  · grind [failed,c2m,m2c,oget]
  intro r₁ g₁ r₂ g₂ hf
  refine ⟨hb, ?_⟩
  intro _ _ bad
  have hn := hf.1.mpr bad
  have he := hf.2 bad
  have hm : some (oget (H2.merr.get g₂)) = H2.merr.get g₂ := by
    cases h : H2.merr.get g₂ <;> simp [h, oget] at *
  simp only [c2m, m2c] at he
  grind

end
end MLKEM.Security.Specification.FO_UU
