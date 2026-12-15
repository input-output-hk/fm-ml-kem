import Zswap.Security.Specification.FO_UU.Inversion.InversionGame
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
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc}

variable [Countable ciphertext]

-- EC: call(_: ={RO2.RO.m, RO1E.FunRO.f, CCA.cstar, UU2.lD} /\ ...).
-- Keep the public key and challenge fixed even when the dummy secret key differs.
set_option maxHeartbeats 600000 in
theorem invert_ow_guess (pk₀ : pkey) :
    equiv[ A(H2BOW(FunRO),KEMROMx2.CCA.O(H2BOW(FunRO),UU2)).guess (pk,c,k) ~
      A(BOWHash(FunRO),KEMROMx2.CCA.O(BOWHash(FunRO),UU2)).guess (pk,c,k) :
      ={arg} ∧ ={glob A} ∧ ={RO2.RO.m,FunRO.f,KEMROMx2.CCA.cstar,UU2.lD} ∧
      (§KEMROMx2.CCA.sk{1}).1.1 = pk₀ ∧ (§KEMROMx2.CCA.sk{2}).1.1 = pk₀ ∧
      §T.PKEROM.OW_PCVA.sk{2} = (§KEMROMx2.CCA.sk{1}).1 ∧
      §KEMROMx2.CCA.cstar{1} = some §T.PKEROM.OW_PCVA.cc{2} ==>
      ={RO2.RO.m,FunRO.f} ∧ (§KEMROMx2.CCA.sk{1}).1.1 = pk₀ ∧
      §T.PKEROM.OW_PCVA.sk{2} = (§KEMROMx2.CCA.sk{1}).1 ∧
      §KEMROMx2.CCA.cstar{1} = some §T.PKEROM.OW_PCVA.cc{2} ∧ ={KEMROMx2.CCA.cstar} ] := by
  equiv_proc_to_stmt
  equiv_call (_ : ={RO2.RO.m,FunRO.f,KEMROMx2.CCA.cstar,UU2.lD} ∧
      (§KEMROMx2.CCA.sk{1}).1.1 = pk₀ ∧ (§KEMROMx2.CCA.sk{2}).1.1 = pk₀ ∧
      §T.PKEROM.OW_PCVA.sk{2} = (§KEMROMx2.CCA.sk{1}).1 ∧
      §KEMROMx2.CCA.cstar{1} = some §T.PKEROM.OW_PCVA.cc{2})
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
    grind
  · ec_auto; ec_progress

end
end Zswap.Security.Specification.FO_UU
