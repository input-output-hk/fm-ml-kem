import MLKEM.Security.Specification.FO_UU.Inversion.InversionAdversary
import MLKEM.Security.Specification.FO_UU.Inversion.InversionOracle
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

-- EC: byequiv : (H1.bad) => //. proc;inline *;rnd;wp.
-- Relate the first failed decryption and the final recovery event.
theorem invert_event (mem : VariableAssignment)
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    |Pr[ Gm3(H2BOW(FunRO),UU2,A).main () @ &mem :
      recovered (§KEMROMx2.CCA.sk).1 §KEMROMx2.CCA.cstar §FunRO.f §RO2.RO.m ] -
      Pr[ Gm3(H2(FunRO),UU2,A).main () @ &mem : §H2.invert ]| ≤
      Pr[ Gm3(H2(FunRO),UU2,A).main () @ &mem : §H1.bad ] := by
  byequiv_bad
  equiv_proc; equiv_rnd
  equiv_call (invert_guess A_ll)
  stmt_inline*; stmt_wp; equiv_rnd; equiv_rnd; equiv_rnd; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp
  equiv_while (={l,m} ∧ ={glob A} ∧ ={H1.bad,H2.merr,H2.invert,J.RF.m} ∧
    ¬ §H1.bad{2} ∧ ¬ §H2.invert{2} ∧ §H2.merr{2} = none)
  · ec_auto; ec_progress
  ec_auto; intros
  constructor
  · grind
  intros
  constructor
  · simp [seen, candidates, m2c, oget]; grind
  intro r₁ g₁ r₂ g₂ h _ _
  refine ⟨by rw [h.1], ?_⟩
  intro hn
  have hv := h.2 hn
  have hu := seen_unique hv.2.2.2
  grind [recovered, m2c, oget]

/-- FO_UU.ec 1047–1149. The one-way game and the inversion event agree
up to a failure of correctness in game 3. -/
theorem bound_invert (mem : VariableAssignment)
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    |Pr[ T.PKEROM.OW_PCVA(FunRO,T.TT,BUUOW).main () @ &mem : §res ] -
      Pr[ Gm3(H2(FunRO),UU2,A).main () @ &mem : §H2.invert ]| ≤
      Pr[ Gm3(H2(FunRO),UU2,A).main () @ &mem : §H1.bad ] := by
  rw [← invert_ow mem]
  exact invert_event mem A_ll

end
end MLKEM.Security.Specification.FO_UU
