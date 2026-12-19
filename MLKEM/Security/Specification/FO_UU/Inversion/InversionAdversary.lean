import MLKEM.Security.Specification.FO_UU.Inversion.InversionHash
import MLKEM.Security.Specification.FO_UU.Inversion.InversionState
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationGuess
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

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc} with glob RA

variable [Countable ciphertext]

-- EC: wp;call(:H1.bad, ... , ={H1.bad}).
-- Couple the three callbacks while no correctness failure has occurred.
set_option maxHeartbeats 1500000 in
theorem invert_guess (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    equiv[ A(H2BOW(FunRO),KEMROMx2.CCA.O(H2BOW(FunRO),UU2)).guess (pk,c,k) ~
      A(H2(FunRO),KEMROMx2.CCA.O(H2(FunRO),UU2)).guess (pk,c,k) :
      ={H1.bad} ∧ (¬ §H1.bad{2} → ={arg} ∧ ={glob A} ∧ ={FunRO.f,KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr,RO2.RO.m,UU2.lD} ∧
      §KEMROMx2.CCA.cstar{2} = some (m2c §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2}) ∧
      dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) = some §H2.mtgt{2} ∧
      seen §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1.1 (oget §KEMROMx2.CCA.cstar{2})
        §FunRO.f{2} §RO2.RO.m{2} §H2.invert{2}) ==>
      ={H1.bad} ∧ (¬ §H1.bad{2} → ={FunRO.f,KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr,RO2.RO.m,UU2.lD} ∧
      §KEMROMx2.CCA.cstar{2} = some (m2c §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2}) ∧
      dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) = some §H2.mtgt{2} ∧
      seen §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1.1 (oget §KEMROMx2.CCA.cstar{2})
        §FunRO.f{2} §RO2.RO.m{2} §H2.invert{2}) ] := by
  equiv_proc_to_stmt
  equiv_call (_ : §H1.bad, ={FunRO.f,KEMROMx2.CCA.sk,KEMROMx2.CCA.cstar,H2.mtgt,H2.invert,H1.bad,H2.merr,RO2.RO.m,UU2.lD} ∧
      §KEMROMx2.CCA.cstar{2} = some (m2c §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2}) ∧
      dec (§KEMROMx2.CCA.sk{2}).1.2 (oget §KEMROMx2.CCA.cstar{2}) = some §H2.mtgt{2} ∧
      seen §H2.mtgt{2} (§KEMROMx2.CCA.sk{2}).1.1 (oget §KEMROMx2.CCA.cstar{2})
        §FunRO.f{2} §RO2.RO.m{2} §H2.invert{2}, ={H1.bad})
  case ll => exact A_ll
  case pre =>
    ec_auto; intros
    constructor
    · grind
    rintro r₁ g₁ r₂ g₂ (hbad | hok)
    · grind
    · exact ⟨hok.2.2.1.1.2.2.2.2.2.1, fun _ => hok.2.2.1⟩
  case oracle =>
    equiv_proc; stmt_sp; stmt_if
    · ec_auto
    · stmt_inline*; stmt_sp; stmt_if <;> ec_auto
    · ec_auto; ec_progress
  case oracle =>
    equiv_proc; ec_auto; ec_progress
  case oracle =>
    simp only [KEM_ROM_x2.POracle_x2.get2.mk_simp]
    equiv_proc_to_stmt; equiv_call invert_get; ec_auto; intros
    constructor
    · grind
    ec_progress
  all_goals try (solve | islossless)
  all_goals try (solve | phoare_conseq (by islossless) (by
    hoare_proc; stmt_inline*; ec_auto))
  upto_left_oracles
  all_goals hoare_proc; stmt_inline*; ec_auto

end
end MLKEM.Security.Specification.FO_UU
