import MLKEM.Security.Specification.FO_UU.Simulation.FailureGuess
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

variable [Countable ciphertext]

attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

-- EC: proc;inline*;wp;rnd{1};wp.
-- Relate the eager table loop before coupling the five samples.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem bound_bad (mem : VariableAssignment) :
    Pr[ Gm2(H2(FunRO),UU2,A).main () @ &mem : §H1.bad ] ≤
    Pr[ T.PKEROM.Correctness_Adv(FunRO,T.TT,BUUC).main () @ &mem : §res ] := by
  byequiv
  equiv_proc; stmt_inline*; stmt_wp; equiv_rnd{1}; stmt_wp
  equiv_ecall (failure_guess §sk{2})
  stmt_wp; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp; equiv_rnd; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp
  equiv_while (={l,m0} ∧ ={glob A} ∧ ¬ §H1.bad{1} ∧ §H2.merr{1} = none ∧
    ¬ §H2.invert{1} ∧ §J.RF.m{1} = FMap.empty)
  · ec_auto; ec_progress
  ec_auto; intros
  have hb := (is_lossless_iff_expected _).mp dbool_ll
  constructor
  · simp (disch := fp_disjoint) only [touched_set_of_le_compl]
    grind
  intros
  constructor
  · simp only [decide_eq_true_eq, assoc, FMap.mem_empty, ne_eq, not_true_eq_false,
      not_false_eq_true, if_true, if_false, ite_self]
    simp (disch := fp_disjoint) only [touched_set_of_le_compl]
    grind [failed,c2m,m2c,oget]
  simp only [ite_self]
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
