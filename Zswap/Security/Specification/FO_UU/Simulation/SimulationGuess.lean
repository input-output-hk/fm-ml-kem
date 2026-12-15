import Zswap.Security.Specification.FO_UU.Simulation.SimulationState
import Zswap.Security.Specification.FO_UU.Simulation.SimulationStart
import Zswap.Security.Specification.FO_UU.Simulation.SimulationHash
import Zswap.Security.Specification.FO_UU.Simulation.SimulationDecrypt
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
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt} with glob RA

variable [Countable ciphertext]

-- Three callbacks on each side carry the cache relation and failure flag.
set_option maxHeartbeats 1500000 in
theorem G1_G2_guess
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    equiv[ A(H1,KEMROMx2.CCA.O(H1,UU1RF)).guess (pk,c,k) ~
      A(H2(FunRO),KEMROMx2.CCA.O(H2(FunRO),UU2)).guess (pk,c,k) :
      ={H1.bad} ∧ (¬ §H1.bad{2} → ={arg} ∧ ={glob A} ∧ ={FunRO.f, KEMROMx2.CCA.cstar, KEMROMx2.CCA.sk, H1.bad} ∧
      consistent (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2} §J.RF.m{1} §RO2.RO.m{1}
        §RO2.RO.m{2} §UU2.lD{2}) ==>
      ={H1.bad} ∧ (¬ §H1.bad{2} → ={res}) ] := by
  -- EC: call(:H1.bad, ... , ={H1.bad}).
  equiv_proc_to_stmt
  equiv_call (_ : §H1.bad, ={FunRO.f, KEMROMx2.CCA.cstar, KEMROMx2.CCA.sk, H1.bad} ∧
      consistent (§KEMROMx2.CCA.sk{2}).1 §FunRO.f{2} §J.RF.m{1} §RO2.RO.m{1}
        §RO2.RO.m{2} §UU2.lD{2}, ={H1.bad})
  case ll => exact A_ll
  case pre => ec_auto; intros; grind
  case oracle =>
    equiv_proc; stmt_sp; stmt_if
    · ec_auto
    · equiv_call G1_G2_dec; ec_auto; intros; grind
    · ec_auto; intros; grind
  case oracle =>
    equiv_proc; ec_auto; intros; grind
  case oracle =>
    simp only [KEM_ROM_x2.POracle_x2.get2.mk_simp]
    equiv_proc_to_stmt; equiv_call G1_G2_get; ec_auto; intros; grind
  all_goals try (solve | islossless)
  all_goals try (solve | phoare_proc; stmt_inline*; islossless)
  all_goals try upto_left_oracles
  all_goals try apply phoareProc_eq_one_of_hoare_lossless (by islossless)
  all_goals try (hoare_proc; stmt_inline*; ec_auto)
  all_goals try (intros; grind)

end
end Zswap.Security.Specification.FO_UU
