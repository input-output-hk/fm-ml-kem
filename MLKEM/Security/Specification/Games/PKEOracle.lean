import MLKEM.Security.Specification.Games.KEM_ROM
import MLKEM.Security.Specification.Games.PKE_ROM

/-! PKE_ROM.ec, theory PKE_ROM (lines 514–759). -/

set_option ec.strict true
namespace MLKEM.Security.Specification.PKE_ROM
open GaudisCrypt GaudisCrypt.EC
variable {in_t out_t pkey skey plaintext ciphertext : Type}
  [Inhabited pkey] [Inhabited skey] [Inhabited plaintext] [Inhabited ciphertext]
open scoped Classical

theory_params where
  dplaintext : SubProbability plaintext
  dplaintext_ll : is_lossless dplaintext

abbrev Oracle := @MLKEM.Security.Specification.Oracle in_t out_t

abbrev Scheme := (@POracle in_t out_t) →ₘ
  (PKE.Scheme (pkey := pkey) (skey := skey) (plaintext := plaintext) (ciphertext := ciphertext))

abbrev Adversary := (@POracle in_t out_t) →ₘ
  (PKE.Adversary (pkey := pkey) (plaintext := plaintext) (ciphertext := ciphertext))

module CPA using (H : Oracle, S : Scheme, A : Adversary) {
  proc main () : Bool {
    var pk : pkey, sk : skey, m0 : plaintext, m1 : plaintext, c : ciphertext, b : Bool, b' : Bool;
    _ <- call H.init ();
    pk, sk <- call S(H).kg ();
    m0, m1 <- call A(H).choose ($pk);
    b <$ dbool;
    c <- call S(H).enc ($pk, if $b then $m1 else $m0);
    b' <- call A(H).guess ($c);
    return decide ($b' = $b)
  };
}

module CPA_L using (H : Oracle, S : Scheme, A : Adversary) {
  proc main () : Bool {
    var pk : pkey, sk : skey, m0 : plaintext, m1 : plaintext, c : ciphertext, b' : Bool;
    _ <- call H.init ();
    pk, sk <- call S(H).kg ();
    m0, m1 <- call A(H).choose ($pk);
    c <- call S(H).enc ($pk, $m0);
    b' <- call A(H).guess ($c);
    return $b'
  };
}

module CPA_R using (H : Oracle, S : Scheme, A : Adversary) {
  proc main () : Bool {
    var pk : pkey, sk : skey, m0 : plaintext, m1 : plaintext, c : ciphertext, b' : Bool;
    _ <- call H.init ();
    pk, sk <- call S(H).kg ();
    m0, m1 <- call A(H).choose ($pk);
    c <- call S(H).enc ($pk, $m1);
    b' <- call A(H).guess ($c);
    return $b'
  };
}

section
declare module S <: Scheme
declare module H <: Oracle {-S}
declare module A <: Adversary {-S, -H}

open MLKEM.Security.Specification.LorR (RandomLR pr_AdvLR_AdvRndLR)

/-- EC's pr_CPA_LR. The initial memory is the same on both sides.
Use equality of the whole global state through sim instead of separate
calls with invariants for the three modules sharing the oracle. -/
theorem pr_CPA_LR (m : VariableAssignment)
    (kg_ll : islossless S(H).kg) (enc_ll : islossless S(H).enc)
    (choose_ll : islossless A(H).choose) (guess_ll : islossless A(H).guess) (init_ll : islossless H.init) :
    |Pr[ CPA_L(H,S,A).main () @ &m : §res ] - Pr[ CPA_R(H,S,A).main () @ &m : §res ]| =
      2 * |Pr[ CPA(H,S,A).main () @ &m : §res ] - 1/2| := by
  -- EC: have -> : Pr[CPA(H,S, A).main() @ &m : res] =
  -- EC:           Pr[RandomLR(CPA_R(H,S,A), CPA_L(H,S,A)).main() @ &m : res].
  have eq : Pr[ CPA(H,S,A).main () @ &m : §res ] =
      Pr[ RandomLR((CPA_R(H,S,A).main), (CPA_L(H,S,A).main)).main () @ &m : §res ] := by
    -- EC: byequiv (_ : ={glob S, glob H, glob A} ==> ={res})=> //.
    byequiv (_ : ={allGlobals} ==> ={res})
    equiv_proc
    -- EC: swap{1} 4-3; seq 1 1 : (={glob S, glob H, glob A, b}); first by rnd.
    stmt_swap{1} 4 -3
    equiv_seq 1 1 : (={allGlobals} ∧ ={b})
    · equiv_auto
    -- EC: if{2}; inline *; wp; call (_: ={c, glob H, glob S, glob A} ==> ...); first by sim.
    stmt_if{2}
    all_goals
      stmt_inline*
      stmt_wp
      equiv_sim
      all_goals ec_close
  -- EC: rewrite -(pr_AdvLR_AdvRndLR (CPA_R(H,S,A)) (CPA_L(H,S,A)) &m) 2:/#.
  rw [eq, ← pr_AdvLR_AdvRndLR, abs_sub_comm]
  -- EC: byphoare => //; proc. by call guess_ll; call enc_ll; call choose_ll; call kg_ll; call init_ll.
  byphoare
  phoare_proc
  phoare_call guess_ll
  phoare_call enc_ll
  phoare_call choose_ll
  phoare_call kg_ll
  phoare_call init_ll
  phoare_auto

end

moduletype CCA_ORC {
  proc dec (c : ciphertext) -> Option plaintext;
}

-- This core game takes both oracle paths. EC's per-procedure call
-- annotation on guess must be checked separately when using this game.
abbrev CCA_ADV := (@POracle in_t out_t) ×ₘ
  (CCA_ORC (ciphertext := ciphertext) (plaintext := plaintext)) →ₘ
  (PKE.Adversary (pkey := pkey) (plaintext := plaintext) (ciphertext := ciphertext))

module_var CCA.cstar : Option ciphertext
module_var CCA.sk : skey

module CCA.O using (H : Oracle, S : Scheme) : CCA_ORC {
  proc dec (c : ciphertext) : (Option plaintext) {
    var m : Option plaintext;
    m <- none;
    if (some $c ≠ $CCA.cstar) {
      m <- call S(H).dec ($CCA.sk, $c);
    }
    return $m
  };
}

module CCA using (H : Oracle, S : Scheme, A : CCA_ADV) {
  proc main () : Bool {
    var pk : pkey, m0 : plaintext, m1 : plaintext, c : ciphertext, b : Bool, b' : Bool;
    _ <- call H.init ();
    CCA.cstar <- none;
    pk, CCA.sk.intoGlobal <- call S(H).kg ();
    m0, m1 <- call A(H,CCA.O(H,S)).choose ($pk);
    b <$ dbool;
    c <- call S(H).enc ($pk, if $b then $m1 else $m0);
    CCA.cstar <- some $c;
    b' <- call A(H,CCA.O(H,S)).guess ($c);
    return decide ($b' = $b)
  };
}

abbrev CORR_ADV := (@POracle in_t out_t) →ₘ
  (PKE.CORR_ADV (pkey := pkey) (skey := skey) (plaintext := plaintext))

module Correctness_Adv using (H : Oracle, S : Scheme, A : CORR_ADV) {
  proc main () : Bool {
    var pk : pkey, sk : skey, c : ciphertext, m : plaintext, m' : Option plaintext;
    _ <- call H.init ();
    pk, sk <- call S(H).kg ();
    m <- call A(H).find ($pk, $sk);
    c <- call S(H).enc ($pk, $m);
    m' <- call S(H).dec ($sk, $c);
    return decide ($m' ≠ some $m)
  };
}

moduletype VA_ORC {
  proc cvo (c : ciphertext) -> Bool;
  proc pco (m : plaintext, c : ciphertext) -> Bool;
}

abbrev PCVA_ADV := (@POracle in_t out_t) ×ₘ
  (VA_ORC (ciphertext := ciphertext) (plaintext := plaintext)) →ₘ
  (PKE.OW_CPA_ADV (pkey := pkey) (plaintext := plaintext) (ciphertext := ciphertext))

module_var OW_PCVA.sk : skey
module_var OW_PCVA.cc : ciphertext

module OW_PCVA.O using (H : Oracle, S : Scheme) : VA_ORC {
  proc cvo (c : ciphertext) : Bool {
    var m : Option plaintext;
    m <- none;
    if ($c ≠ $OW_PCVA.cc) {
      m <- call S(H).dec ($OW_PCVA.sk, $c);
    }
    return decide ($m ≠ none)
  };
  proc pco (m : plaintext, c : ciphertext) : Bool {
    var m' : Option plaintext;
    m' <- call S(H).dec ($OW_PCVA.sk, $c);
    return decide ($m' = some $m)
  };
}

module OW_PCVA using (H : Oracle, S : Scheme, A : PCVA_ADV) {
  proc main () : Bool {
    var pk : pkey, m : plaintext, m' : Option plaintext, b : Bool;
    _ <- call H.init ();
    pk, OW_PCVA.sk.intoGlobal <- call S(H).kg ();
    m <$ dplaintext;
    OW_PCVA.cc <- call S(H).enc ($pk, $m);
    m' <- call A(H,OW_PCVA.O(H,S)).find ($pk, $OW_PCVA.cc);
    b <- call OW_PCVA.O(H,S).pco (($m').getD default, $OW_PCVA.cc);
    return if $m' = none then false else $b
  };
}

end MLKEM.Security.Specification.PKE_ROM
