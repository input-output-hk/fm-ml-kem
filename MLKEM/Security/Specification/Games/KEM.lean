import MLKEM.Security.Specification.Games.LorR
import GaudisCrypt.Logic.ECSeq
import GaudisCrypt.Logic.StmtSwapCall
import GaudisCrypt.Logic.ECCallEquiv
import GaudisCrypt.Logic.ECInline
import GaudisCrypt.Logic.ECSim
import GaudisCrypt.Logic.ECLossless
import GaudisCrypt.Logic.ECModuleBinders
import MLKEM.Security.Specification.Probability.MuMem
import GaudisCrypt.Syntax.Theory
import GaudisCrypt.Syntax.ModuleVar
import GaudisCrypt.Logic.ECAutoStrict

/-! The ordinary KEM games in KEM_ROM.ec, lines 4–159. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.KEM
open GaudisCrypt GaudisCrypt.EC

variable {pkey skey key ciphertext : Type}
  [Inhabited pkey] [Inhabited skey] [Inhabited key] [Inhabited ciphertext]
open scoped Classical

theory_params where
  dkey : SubProbability key
  dkey_ll : is_lossless dkey
  dkey_uni : is_uniform dkey
  dkey_fu : is_full dkey

moduletype Scheme {
  proc kg () -> (pkey × skey);
  proc enc (pk : pkey) -> (ciphertext × key);
  proc dec (sk : skey, c : ciphertext) -> Option key;
}

module Correctness using (S : Scheme) {
  proc main () : Bool {
    var pk : pkey, sk : skey, c : ciphertext, k : key, k' : Option key;
    pk, sk <- call S.kg ();
    c, k <- call S.enc ($pk);
    k' <- call S.dec ($sk, $c);
    return decide ($k' ≠ some $k)
  };
}

moduletype Adversary {
  proc guess (pk : pkey, c : ciphertext, k : key) -> Bool;
}

module CPA using (S : Scheme, A : Adversary) {
  proc main () : Bool {
    var pk : pkey, sk : skey, k1 : key, ck0 : ciphertext × key, b : Bool, b' : Bool;
    pk, sk <- call S.kg ();
    b <$ dbool;
    k1 <$ dkey;
    ck0 <- call S.enc ($pk);
    b' <- call A.guess ($pk, ($ck0).1, if $b then $k1 else ($ck0).2);
    return decide ($b' = $b)
  };
}

module CPA_L using (S : Scheme, A : Adversary) {
  proc main () : Bool {
    var pk : pkey, sk : skey, k1 : key, ck0 : ciphertext × key, b' : Bool;
    pk, sk <- call S.kg ();
    k1 <$ dkey;
    ck0 <- call S.enc ($pk);
    b' <- call A.guess ($pk, ($ck0).1, ($ck0).2);
    return $b'
  };
}

module CPA_R using (S : Scheme, A : Adversary) {
  proc main () : Bool {
    var pk : pkey, sk : skey, k1 : key, ck0 : ciphertext × key, b' : Bool;
    pk, sk <- call S.kg ();
    k1 <$ dkey;
    ck0 <- call S.enc ($pk);
    b' <- call A.guess ($pk, ($ck0).1, $k1);
    return $b'
  };
}

section
declare module S <: Scheme
declare module A <: Adversary {-S}

open MLKEM.Security.Specification.LorR (RandomLR pr_AdvLR_AdvRndLR)

/-- EC's pr_CPA_LR. Separate global equalities let call track each
module's state across calls to the other. -/
theorem pr_CPA_LR (m : VariableAssignment)
    (kg_ll : islossless S.kg) (enc_ll : islossless S.enc)
    (guess_ll : islossless A.guess) :
    |Pr[ CPA_L(S,A).main () @ &m : §res ] - Pr[ CPA_R(S,A).main () @ &m : §res ]| =
      2 * |Pr[ CPA(S,A).main () @ &m : §res ] - 1/2| := by
  -- EC: have -> : Pr[CPA(S, A).main() @ &m : res] =
  -- EC:           Pr[RandomLR(CPA_R(S,A), CPA_L(S,A)).main() @ &m : res].
  have eq : Pr[ CPA(S,A).main () @ &m : §res ] =
      Pr[ RandomLR((CPA_R(S,A).main), (CPA_L(S,A).main)).main () @ &m : §res ] := by
    -- EC: byequiv (_ : ={glob S, glob A} ==> ={res})=> //.
    byequiv (_ : ={glob S} ∧ ={glob A} ==> ={res})
    equiv_proc
    -- EC: swap{1} 2-1; seq 1 1 : (={glob S, glob A, b}); first by rnd.
    stmt_swap{1} 2 -1
    equiv_seq 1 1 : (={glob S} ∧ ={glob A} ∧ ={b})
    · equiv_auto
    -- EC: if{2}; inline *; wp; do 2! call (_: true); rnd; call(_:true); auto => /> /#.
    stmt_if{2}
    all_goals
      stmt_inline*
      stmt_wp
      iterate 2 equiv_call (_ : True)
      equiv_rnd
      equiv_call (_ : True)
      equiv_auto
  -- EC: rewrite -(pr_AdvLR_AdvRndLR (CPA_R(S,A)) (CPA_L(S,A)) &m) 2:/#.
  rw [eq, ← pr_AdvLR_AdvRndLR, abs_sub_comm]
  -- EC: byphoare => //; proc. by call guess_ll; call enc_ll; rnd; call kg_ll; auto => />; smt(dkey_ll).
  byphoare
  phoare_proc
  phoare_call guess_ll
  phoare_call enc_ll
  phoare_rnd
  phoare_call kg_ll
  phoare_auto
  intros; exact dkey_ll

end

moduletype CCA_ORC {
  proc dec (c : ciphertext) -> Option key;
}

abbrev CCA_ADV := CCA_ORC →ₘ Adversary

module_var CCA.cstar : Option ciphertext
module_var CCA.sk : skey

module CCA.O using (S : Scheme) : CCA_ORC {
  proc dec (c : ciphertext) : (Option key) {
    var k : Option key;
    k <- none;
    if (some $c ≠ $CCA.cstar) {
      k <- call S.dec ($CCA.sk, $c);
    }
    return $k
  };
}

module CCA using (S : Scheme, A : CCA_ADV) {
  proc main () : Bool {
    var pk : pkey, k1 : key, ck0 : ciphertext × key, b : Bool, b' : Bool;
    CCA.cstar <- none;
    pk, CCA.sk.intoGlobal <- call S.kg ();
    k1 <$ dkey;
    b <$ dbool;
    ck0 <- call S.enc ($pk);
    CCA.cstar <- some ($ck0).1;
    b' <- call A(CCA.O(S)).guess ($pk, ($ck0).1, if $b then $k1 else ($ck0).2);
    return decide ($b' = $b)
  };
}

end MLKEM.Security.Specification.KEM
