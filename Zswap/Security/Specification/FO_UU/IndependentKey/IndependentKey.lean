import Zswap.Security.Specification.FO_UU.IndependentKey.IndependentGame
import Zswap.Security.Specification.FO_UU.Oracles.EagerBound

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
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
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt}

variable [Countable ciphertext]

-- EC: proc. swap {1} [9..10] 8. swap {1} 9 7. swap {2} 9 7. swap {2} 19 -3.
-- Match the eager initialization and couple only the selected key.
set_option maxHeartbeats 1300000 in
theorem G3adv_eq (mem : VariableAssignment) :
    Pr[ Gm3(H2(FunRO),UU2,A).main () @ &mem : §res ] =
    Pr[ Gm3(H2(FunRO),UU2,A).main_0adv () @ &mem : §res ] := by
  byequiv
  equiv_proc
  stmt_swap{1} 10 8
  stmt_swap{1} 9 8
  stmt_swap{2} 19 -10
  stmt_swap{2} 10 7
  equiv_rnd
  equiv_call (_ : ={H1.bad,H2.merr,H2.mtgt,H2.invert,J.RF.m,FunRO.f,RO2.RO.m,
    KEMROMx2.CCA.cstar,KEMROMx2.CCA.sk,UU2.lD})
  · equiv_proc; stmt_sp; stmt_if
    · ec_auto
    · stmt_inline*; stmt_sp; stmt_if <;> ec_auto
    · ec_auto
  · equiv_proc; ec_auto
  · equiv_proc; stmt_inline*; ec_auto
    have split_get (p : Prop) [Decidable p] (x y : VariableAssignment) :
        (FVP.fvP A).touched_getter.get (if p then x else y) =
        if p then (FVP.fvP A).touched_getter.get x else (FVP.fvP A).touched_getter.get y := by
      split <;> rfl
    simp (disch := fp_disjoint) only [touched_set_of_le_compl, split_get, ite_self]
    ec_prep
  equiv_seq 16 16 : (={glob A} ∧ ={b,pk,cm,H1.bad,H2.merr,H2.mtgt,H2.invert,J.RF.m,FunRO.f,RO2.RO.m,
    KEMROMx2.CCA.cstar,KEMROMx2.CCA.sk,UU2.lD})
  · stmt_inline*; stmt_wp; equiv_rnd; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp
    equiv_while (={l,m} ∧ ={glob A} ∧ ={H1.bad,H2.merr,H2.invert,J.RF.m})
    · ec_auto; ec_progress
    ec_auto; ec_progress
  have hk := (is_lossless_iff_expected _).mp dkey_ll
  equiv_case (§b{1})
  · equiv_rnd{1}; ec_auto; intros
    refine ⟨hk, ?_⟩
    intros
    constructor
    · grind
    ec_progress
  · stmt_swap{1} 1 1; equiv_rnd{1}; ec_auto; intros
    refine ⟨hk, ?_⟩
    intros
    constructor
    · grind
    ec_progress

end
end Zswap.Security.Specification.FO_UU
