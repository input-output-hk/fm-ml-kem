import Zswap.Security.Specification.FO_UU.Simulation.SimulationGames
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


/-- The second hash query may reveal an earlier decryption. On the first
failure we record bad and no longer require the two results to agree. -/
theorem G1_G2_get :
    equiv[ H1.get2 (m) ~ H2(FunRO).get2 (x) :
      §m{1} = §x{2} ∧ ={FunRO.f, KEMROMx2.CCA.sk} ∧ ¬ §H1.bad{1} ∧ ¬ §H1.bad{2} ∧
        consistent (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2} §J.RF.m{1} §RO2.RO.m{1}
          §RO2.RO.m{2} §UU2.lD{2} ==>
      ={H1.bad} ∧ (¬ §H1.bad{2} → ={res} ∧
        consistent (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2} §J.RF.m{1} §RO2.RO.m{1}
          §RO2.RO.m{2} §UU2.lD{2}) ] := by
  -- EC: proc;inline *. swap {1} 3 -2; swap {2} 8 -7;seq 1 1 : (#pre /\ ={k}).
  equiv_proc; stmt_inline*; ec_auto; ec_prep
  rename_i h₁ h₂ h
  have b₁ : bad₁ = false := by simp_all
  have b₂ : bad₂ = false := by simp_all
  by_cases hm : dec sk₂.1.2 (enc (f₂ m₂) sk₂.1.1 m₂) = some m₂
  · have hs := consistent_query h m₂ a hm
    simp [m2c] at hs
    simp [hm,b₁,b₂]
    refine ⟨congrArg oget hs.2, ?_⟩
    convert hs.1 using 1
    split_ifs <;> simp_all
  · simp [hm]

end Zswap.Security.Specification.FO_UU
