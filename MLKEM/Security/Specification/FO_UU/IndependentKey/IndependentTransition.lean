import MLKEM.Security.Specification.FO_UU.IndependentKey.IndependentGuess
import MLKEM.Security.Specification.FO_UU.IndependentKey.IndependentFailure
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

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt} with glob RA

variable [Countable ciphertext]

-- Couple the eager table loop and the challenge, then split on initial correctness.
set_option maxHeartbeats 600000 in
theorem G2_G3 (mem : VariableAssignment)
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    |Pr[ Gm2(H2(FunRO),UU2,A).main () @ &mem : §res ] -
      Pr[ Gm3(H2(FunRO),UU2,A).main () @ &mem : §res ]| ≤
      Pr[ Gm3(H2(FunRO),UU2,A).main () @ &mem : §H2.invert ] := by
  -- EC: byequiv : (H2.invert) => //. proc. inline *.
  byequiv_bad
  equiv_proc; stmt_inline{1} 0; equiv_rnd; stmt_wp
  equiv_seq 12 18 : (={glob A} ∧ ={pk,k1,H1.bad,H2.merr,H2.mtgt,H2.invert,FunRO.f,
    KEMROMx2.CCA.cstar,KEMROMx2.CCA.sk} ∧ §b0{1} = §b{2} ∧ ¬ §H2.invert{2} ∧
    (§ck0{1}).1 = §cm{2} ∧ (¬ §H1.bad{2} → (§ck0{1}).2 = §k2{2}) ∧
    §KEMROMx2.CCA.cstar{2} ≠ none ∧
    (¬ §H1.bad{2} ↔ some §H2.mtgt{2} = dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2})) ∧
    offTarget §KEMROMx2.CCA.cstar{2} §H2.mtgt{2} §UU2.lD{1} §UU2.lD{2} §RO2.RO.m{1} §RO2.RO.m{2})
  · -- EC: swap{2} [11..12] -10. (* k1 k2 *)
    -- Move only the independent second key, after the bit and target.
    stmt_swap{2} 10 2
    stmt_inline*; stmt_wp; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp; equiv_rnd; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp
    equiv_while (={l,m} ∧ ={glob A} ∧ ={H1.bad,H2.merr,H2.invert,J.RF.m} ∧
      ¬ §H1.bad{2} ∧ ¬ §H2.invert{2} ∧ §H2.merr{2} = none)
    · ec_auto; ec_progress
    ec_auto; intros
    constructor
    · grind
    intros
    simp only [decide_eq_true_eq, assoc, FMap.mem_empty, ne_eq, not_true_eq_false,
      not_false_eq_true, if_true, if_false, ite_self]
    simp (disch := fp_disjoint) only [touched_set_of_le_compl]
    grind [offTarget, assoc_cons, FMap.get_setE, oget]
  -- EC: case (H1.bad{1}).
  equiv_case (§H1.bad{1})
  · equiv_call (G2_G3_failure A_ll); ec_auto; ec_progress
  · equiv_call (G2_G3_guess A_ll); ec_auto; ec_progress

end
end MLKEM.Security.Specification.FO_UU
