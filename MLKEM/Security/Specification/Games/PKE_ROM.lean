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

/-! PKE_ROM.ec, theory PKE. The finite message space and the three
properties of dplaintext are EC's FinType clone and distribution attributes.
OWvsIND.boundl uses the support calculation in eps_msgE. -/

set_option ec.strict true

namespace MLKEM.Security.Specification.PKE
open GaudisCrypt GaudisCrypt.EC

variable {pkey skey plaintext ciphertext : Type}
  [Inhabited pkey] [Inhabited skey] [Inhabited plaintext] [Inhabited ciphertext]

open scoped Classical

theory_params where
  dplaintext : SubProbability plaintext
  dplaintext_ll : is_lossless dplaintext
  dplaintext_fu : is_full dplaintext
  dplaintext_uni : is_uniform dplaintext

moduletype Scheme {
  proc kg () -> (pkey × skey);
  proc enc (pk : pkey, m : plaintext) -> ciphertext;
  proc dec (sk : skey, c : ciphertext) -> Option plaintext;
}

moduletype CORR_ADV {
  proc find (pk : pkey, sk : skey) -> plaintext;
}

module Correctness_Adv using (S : Scheme, A : CORR_ADV) {
  proc main () : Bool {
    var pk : pkey, sk : skey, c : ciphertext, m : plaintext, m' : Option plaintext;
    pk, sk <- call S.kg ();
    m <- call A.find ($pk, $sk);
    c <- call S.enc ($pk, $m);
    m' <- call S.dec ($sk, $c);
    return decide ($m' ≠ some $m)
  };
}

moduletype Adversary {
  proc choose (pk : pkey) -> (plaintext × plaintext);
  proc guess (c : ciphertext) -> Bool;
}

module CPA using (S : Scheme, A : Adversary) {
  proc main () : Bool {
    var pk : pkey, sk : skey, m0 : plaintext, m1 : plaintext, c : ciphertext, b : Bool, b' : Bool;
    pk, sk <- call S.kg ();
    m0, m1 <- call A.choose ($pk);
    b <$ dbool;
    c <- call S.enc ($pk, if $b then $m1 else $m0);
    b' <- call A.guess ($c);
    return decide ($b' = $b)
  };
}

module CPA_L using (S : Scheme, A : Adversary) {
  proc main () : Bool {
    var pk : pkey, sk : skey, m0 : plaintext, m1 : plaintext, c : ciphertext, b' : Bool;
    pk, sk <- call S.kg ();
    m0, m1 <- call A.choose ($pk);
    c <- call S.enc ($pk, $m0);
    b' <- call A.guess ($c);
    return $b'
  };
}

module CPA_R using (S : Scheme, A : Adversary) {
  proc main () : Bool {
    var pk : pkey, sk : skey, m0 : plaintext, m1 : plaintext, c : ciphertext, b' : Bool;
    pk, sk <- call S.kg ();
    m0, m1 <- call A.choose ($pk);
    c <- call S.enc ($pk, $m1);
    b' <- call A.guess ($c);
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
    (choose_ll : islossless A.choose) (guess_ll : islossless A.guess) :
    |Pr[ CPA_L(S,A).main () @ &m : §res ] - Pr[ CPA_R(S,A).main () @ &m : §res ]| =
      2 * |Pr[ CPA(S,A).main () @ &m : §res ] - 1/2| := by
  -- EC: have -> : Pr[CPA(S, A).main() @ &m : res] =
  -- EC:           Pr[RandomLR(CPA_R(S,A), CPA_L(S,A)).main() @ &m : res].
  have eq : Pr[ CPA(S,A).main () @ &m : §res ] =
      Pr[ RandomLR((CPA_R(S,A).main), (CPA_L(S,A).main)).main () @ &m : §res ] := by
    -- EC: byequiv (_ : ={glob S, glob A} ==> ={res})=> //.
    byequiv (_ : ={glob S} ∧ ={glob A} ==> ={res})
    equiv_proc
    -- EC: swap{1} 3-2; seq 1 1 : (={glob S, glob A, b}); first by rnd.
    stmt_swap{1} 3 -2
    equiv_seq 1 1 : (={glob S} ∧ ={glob A} ∧ ={b})
    · equiv_auto
    -- EC: if{2}; inline *; wp; do 4! call (_: true); auto => /> /#.
    stmt_if{2}
    all_goals
      stmt_inline*
      stmt_wp
      iterate 4 equiv_call (_ : True)
      equiv_auto
  -- EC: rewrite -(pr_AdvLR_AdvRndLR (CPA_R(S,A)) (CPA_L(S,A)) &m) 2:/#.
  rw [eq, ← pr_AdvLR_AdvRndLR, abs_sub_comm]
  -- EC: byphoare => //; proc. by call guess_ll; call enc_ll; call choose_ll; call kg_ll.
  byphoare
  phoare_proc
  phoare_call guess_ll
  phoare_call enc_ll
  phoare_call choose_ll
  phoare_call kg_ll
  phoare_auto

end

moduletype OW_CPA_ADV {
  proc find (pk : pkey, c : ciphertext) -> Option plaintext;
}

variable [Fintype plaintext]

noncomputable def eps_msg : ℝ := 1 / Fintype.card plaintext

/-- EC: lemma eps_msgE x : mu1 dplaintext x = eps_msg.
Gaudi's mu1_uni_ll at full support includes the support rewrite. -/
theorem eps_msgE (x : plaintext) : mu1 dplaintext x = eps_msg := by
  -- EC: by smt(dplaintext_fu MFinT.perm_eq_enum_to_seq perm_eq_size
  -- EC:        mu1_uni_ll dplaintext_uni dplaintext_ll @MFinT).
  exact mu1_uni_ll dplaintext_uni dplaintext_ll dplaintext_fu x

module_var OW_CPA.pk : pkey
module_var OW_CPA.sk : skey
module_var OW_CPA.m : plaintext
module_var OW_CPA.cc : ciphertext
module_var OW_CPA.m' : Option plaintext

module OW_CPA.O using (S : Scheme) {
  proc pco (sk : skey, m : plaintext, c : ciphertext) : Bool {
    var m'' : Option plaintext;
    m'' <- call S.dec ($sk, $c);
    return decide ($m'' = some $m)
  };
}

module OW_CPA using (S : Scheme, A : OW_CPA_ADV) {
  proc main_perfect () : Bool {
    OW_CPA.pk, OW_CPA.sk <- call S.kg ();
    OW_CPA.m <$ dplaintext;
    OW_CPA.cc <- call S.enc ($OW_CPA.pk, $OW_CPA.m);
    OW_CPA.m' <- call A.find ($OW_CPA.pk, $OW_CPA.cc);
    return decide ($OW_CPA.m' = some $OW_CPA.m)
  };
  proc main () : Bool {
    var b : Bool;
    OW_CPA.pk, OW_CPA.sk <- call S.kg ();
    OW_CPA.m <$ dplaintext;
    OW_CPA.cc <- call S.enc ($OW_CPA.pk, $OW_CPA.m);
    OW_CPA.m' <- call A.find ($OW_CPA.pk, $OW_CPA.cc);
    b <- call OW_CPA.O(S).pco ($OW_CPA.sk, ($OW_CPA.m').getD default, $OW_CPA.cc);
    return if $OW_CPA.m' = none then false else $b
  };
}

module_var BOWp.m'' : Option plaintext

module BOWp using (S : Scheme, A : OW_CPA_ADV) : CORR_ADV {
  proc find (_pk : pkey, _sk : skey) : plaintext {
    OW_CPA.m <$ dplaintext;
    return $OW_CPA.m
  };
  proc main () : Bool {
    var pk : pkey, sk : skey;
    pk, sk <- call S.kg ();
    _ <- call BOWp(S,A).find ($pk, $sk);
    OW_CPA.cc <- call S.enc ($pk, $OW_CPA.m);
    OW_CPA.m' <- call A.find ($pk, $OW_CPA.cc);
    BOWp.m'' <- call S.dec ($sk, $OW_CPA.cc);
    return decide ($BOWp.m'' ≠ some $OW_CPA.m)
  };
}

moduletype OWL_CPA_ADV {
  proc find (pk : pkey, c : ciphertext) -> List plaintext;
}

module_var OWL_CPA.pk : pkey
module_var OWL_CPA.sk : skey
module_var OWL_CPA.m : plaintext
module_var OWL_CPA.cc : ciphertext
module_var OWL_CPA.l : List plaintext

module OWL_CPA using (S : Scheme, A : OWL_CPA_ADV) {
  proc main () : Bool {
    OWL_CPA.pk, OWL_CPA.sk <- call S.kg ();
    OWL_CPA.m <$ dplaintext;
    OWL_CPA.cc <- call S.enc ($OWL_CPA.pk, $OWL_CPA.m);
    OWL_CPA.l <- call A.find ($OWL_CPA.pk, $OWL_CPA.cc);
    return decide ($OWL_CPA.m ∈ $OWL_CPA.l)
  };
}

namespace OWvsIND

module_var Bowl.m0 : plaintext
module_var Bowl.m1 : plaintext
module_var Bowl.pk : pkey
module_var Bowl.l : List plaintext

module Bowl using (A : OWL_CPA_ADV) : Adversary {
  proc choose (_pk : pkey) : (plaintext × plaintext) {
    Bowl.pk <- $_pk;
    Bowl.m0 <$ dplaintext;
    Bowl.m1 <$ dplaintext;
    return ($Bowl.m0, $Bowl.m1)
  };
  proc guess (c : ciphertext) : Bool {
    var b : Bool;
    b <$ dbool;
    Bowl.l <- call A.find ($Bowl.pk, $c);
    return if ($Bowl.m0 ∈ $Bowl.l ↔ $Bowl.m1 ∈ $Bowl.l) then $b
           else if $Bowl.m0 ∈ $Bowl.l then false else true
  };
}

module Aux using (S : Scheme, A : OWL_CPA_ADV) {
  proc main0 () : Bool {
    var pk : pkey, sk : skey, c : ciphertext, b : Bool;
    pk, sk <- call S.kg ();
    Bowl.pk <- $pk;
    Bowl.m0 <$ dplaintext;
    Bowl.m1 <$ dplaintext;
    c <- call S.enc ($pk, $Bowl.m0);
    b <$ dbool;
    Bowl.l <- call A.find ($pk, $c);
    return if ($Bowl.m0 ∈ $Bowl.l ↔ $Bowl.m1 ∈ $Bowl.l) then $b
           else if $Bowl.m0 ∈ $Bowl.l then false else true
  };
  proc main1 () : Bool {
    var pk : pkey, sk : skey, c : ciphertext, b : Bool;
    pk, sk <- call S.kg ();
    Bowl.pk <- $pk;
    Bowl.m0 <$ dplaintext;
    Bowl.m1 <$ dplaintext;
    c <- call S.enc ($pk, $Bowl.m1);
    b <$ dbool;
    Bowl.l <- call A.find ($pk, $c);
    return if ($Bowl.m0 ∈ $Bowl.l ↔ $Bowl.m1 ∈ $Bowl.l) then $b
           else if $Bowl.m0 ∈ $Bowl.l then false else true
  };
}

module BL using (A : OW_CPA_ADV) : OWL_CPA_ADV {
  proc find (pk : pkey, c : ciphertext) : (List plaintext) {
    var m' : Option plaintext;
    m' <- call A.find ($pk, $c);
    return if $m' = none then [] else [($m').getD default]
  };
}

/-- EC: lemma boundl l MAX. Keep the integer limit, even for an empty list. -/
theorem boundl (l : List plaintext) (MAX : ℤ) (hMAX : 0 ≤ MAX) :
    mu dplaintext (fun x => (l.length : ℤ) ≤ MAX ∧ x ∈ l) ≤ (MAX : ℝ) * eps_msg := by
  have he : 0 ≤ eps_msg := by unfold eps_msg; positivity
  -- EC: case: (! size l <= MAX) => *.
  by_cases large : ¬ (l.length : ℤ) ≤ MAX
  · -- EC: rewrite ?mu0 /=; smt(MFinT.card_gt0).
    simp only [large, false_and, mu, SubProbability.expected_eq_tsum, indicatorE_of_not
      (not_false : ¬ False), zero_mul, tsum_zero, ENNReal.toReal_zero]
    exact mul_nonneg (by exact_mod_cast hMAX) he
  -- EC: have := Mu_mem.mu_mem_le_size l dplaintext eps_msg _.
  have H := Mu_mem.mu_mem_le_size l dplaintext eps_msg (by
    -- EC: move => *; rewrite mu1_uni ...
    intro x _
    rw [mu_pred1, eps_msgE])
  -- EC: apply (StdOrder.RealOrder.ler_trans _ _ _ H).
  have le := not_not.mp large
  simp only [le, true_and]
  exact H.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast le) he)

end OWvsIND
end MLKEM.Security.Specification.PKE
