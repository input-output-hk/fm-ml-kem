import Zswap.Security.Specification.FO_UU.Online.OnlineGame
import Zswap.Security.Specification.FO_UU.Online.OnlineCount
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
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf}

variable [Countable ciphertext]
-- EC: call(: ={glob PKEROM.OW_PCVA,RO1E.FunRO.f,RO2.RO.m,glob CCA,UU2.lD} /\ ...).
-- Keep the match count exact across all three callbacks.
set_option maxHeartbeats 1500000 in
theorem owmod_guess (pk₀ : pkey) :
    equiv[ A(BOWHash(FunRO),KEMROMx2.CCA.O(BOWHash(FunRO),UU2)).guess (pk,c,k) ~
      A(Counted(H2BOWMod(FunRO)),KEMROMx2.CCA.O(Counted(H2BOWMod(FunRO)),UU2)).guess (pk,c,k) :
      ={arg} ∧ ={glob A} ∧ ={T.PKEROM.OW_PCVA.sk,T.PKEROM.OW_PCVA.cc,RO2.RO.m,FunRO.f,KEMROMx2.CCA.cstar,
        KEMROMx2.CCA.sk,UU2.lD} ∧ (§KEMROMx2.CCA.sk{2}).1.1 = pk₀ ∧
      §KEMROMx2.CCA.cstar{2} = some §T.PKEROM.OW_PCVA.cc{2} ∧
      countedMatches pk₀ §T.PKEROM.OW_PCVA.cc{2} §FunRO.f{2}
        §RO2.RO.m{2} §H2BOWMod.crd{2} §H2BOWMod.mf{2} ==>
      ={T.PKEROM.OW_PCVA.sk,T.PKEROM.OW_PCVA.cc,FunRO.f} ∧
      uniqueQuery pk₀ (oget §KEMROMx2.CCA.cstar{1}) §FunRO.f{1} §RO2.RO.m{1} =
        if §H2BOWMod.crd{2} = 1 then §H2BOWMod.mf{2} else none ] := by
  equiv_proc_to_stmt
  equiv_call (_ : ={T.PKEROM.OW_PCVA.sk,T.PKEROM.OW_PCVA.cc,RO2.RO.m,FunRO.f,KEMROMx2.CCA.cstar,
        KEMROMx2.CCA.sk,UU2.lD} ∧ (§KEMROMx2.CCA.sk{2}).1.1 = pk₀ ∧
      §KEMROMx2.CCA.cstar{2} = some §T.PKEROM.OW_PCVA.cc{2} ∧
      countedMatches pk₀ §T.PKEROM.OW_PCVA.cc{2} §FunRO.f{2}
        §RO2.RO.m{2} §H2BOWMod.crd{2} §H2BOWMod.mf{2})
  · equiv_proc; stmt_sp; stmt_if
    · ec_auto
    · stmt_inline*; stmt_sp; stmt_if <;> ec_auto
    · ec_auto
  · equiv_proc; stmt_inline*; ec_auto; ec_progress
  · equiv_proc; stmt_inline*; ec_auto
    have split_get (p : Prop) [Decidable p] (x y : VariableAssignment) :
        (FVP.fvP A).touched_getter.get (if p then x else y) =
        if p then (FVP.fvP A).touched_getter.get x else (FVP.fvP A).touched_getter.get y := by
      split <;> rfl
    simp (disch := fp_disjoint) only [touched_set_of_le_compl, split_get, ite_self]
    ec_prep
    rename_i h
    simp only [Option.some.injEq]
    split
    · apply counted_step h; assumption
    · exact h

  · ec_auto; intros; grind [counted_unique, oget]

end
end Zswap.Security.Specification.FO_UU
