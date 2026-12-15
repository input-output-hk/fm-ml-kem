import MLKEM.Security.Specification.FO_UU.Inversion.InversionQueries
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound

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

-- EC: proc;inline *; case (m{1} \notin RO2.RO.m{1}).
-- Expand the two oracle implementations and check their filtered sets.
theorem invert_get :
    equiv[ H2BOW(FunRO).get2 (x) ~ H2(FunRO).get2 (x) :
      ={arg} ∧ ¬ §H1.bad{2} ∧ ={FunRO.f,KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr,RO2.RO.m,UU2.lD} ∧
      §KEMROMx2.CCA.cstar{2} = some (m2c §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2}) ∧
      dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) = some §H2.mtgt{2} ∧
      seen §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1.1 (oget §KEMROMx2.CCA.cstar{2})
        §FunRO.f{2} §RO2.RO.m{2} §H2.invert{2} ==>
      ={H1.bad} ∧ (¬ §H1.bad{2} → ={res} ∧ ={FunRO.f,KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr,RO2.RO.m,UU2.lD} ∧
      §KEMROMx2.CCA.cstar{2} = some (m2c §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2}) ∧
      dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) = some §H2.mtgt{2} ∧
      seen §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1.1 (oget §KEMROMx2.CCA.cstar{2})
        §FunRO.f{2} §RO2.RO.m{2} §H2.invert{2}) ] := by
  equiv_proc; stmt_inline*; ec_auto; ec_prep
  rename_i hbad hd h
  intro hi
  have hm : dec sk₂.1.2 (enc (f₂ m₂) sk₂.1.1 m₂) = some m₂ := by grind
  simp [hm, hbad, hd]
  simpa using seen_update h sk₂.1.2 rfl hd m₂ hm
    (if assoc lD₂ (enc (f₂ m₂) sk₂.1.1 m₂) ≠ none then
      oget (assoc lD₂ (enc (f₂ m₂) sk₂.1.1 m₂)) else a)

end MLKEM.Security.Specification.FO_UU
