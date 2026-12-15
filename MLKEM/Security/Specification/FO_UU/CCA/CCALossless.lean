import MLKEM.Security.Specification.FO_UU.CCA.CCACorrectnessCount
import MLKEM.Security.Specification.FO_UU.CCA.CCARecoveryCount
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

-- Check the nested oracle applications and the reduction's global writes.
@[fp_bound] theorem fvP_Counted : FVP.fvP Counted ≤
    (CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint) := by
  fp_module (Lens.pair CountHx2.c_ht CountHx2.c_hu)

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f, -UU2.lD,
  -H1.bad, -H2.merr, -H2.invert, -H2.mtgt, -CountHx2.c_ht, -CountHx2.c_hu,
  -T.PKEROM.OW_PCVA.sk, -T.PKEROM.OW_PCVA.cc, -H2BOWMod.crd, -H2BOWMod.mf, -T.CO1.pk, -T.CO1.sk, -T.CO1.i, -T.CO1.bad, -T.CO1.queried, -T.CO1.counter,
  -T.CountO.c_h, -T.CountO.c_cvo, -T.CountO.c_pco} with glob RA

variable [Countable ciphertext]

declare module H <: T.Hash {-RA}
declare module V <: T.PKEROM.VA_ORC {-RA}

-- EC: by move => *;proc;inline *; call(:true);islossless.
-- The encapsulation calls the first hash through two aliases.
theorem BUUC_ll (h : islossless H.get)
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    islossless BUUC(H).find := by
  islossless
  all_goals try assumption
  all_goals try (apply @A_ll _ ⟨by fp_finite,by fp_disjoint⟩ _ ⟨by fp_finite,by fp_disjoint⟩)
  all_goals try (solve | islossless <;> assumption)
  simp only [HT.apply_simp, HT.get.apply_simp, H2B.apply_simp, H2B.get1.apply_simp,
    KEM_ROM_x2.POracle_x2.get1.mk_simp, KEM_ROM_x2.Oracle_x2.get1.mk_simp]
  exact h

theorem BUUCI_ll (h : islossless H.get)
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    islossless BUUCI(H).find := by
  islossless
  all_goals try assumption
  apply @A_ll _ ⟨by fp_finite,by fp_disjoint⟩ _ ⟨by fp_finite,by fp_disjoint⟩
  all_goals first | assumption | (islossless <;> assumption)

theorem BUUOWMod_ll (h : islossless H.get)
    (A_ll : ∀ (H <: KEMROMx2.POracle_x2 {-RA}), ∀ (O <: (KEM.CCA_ORC (ciphertext := ciphertext)
      (key := key)) {-RA}), islossless O.dec → islossless H.get1 → islossless H.get2 →
      islossless A(H,O).guess) :
    islossless BUUOWMod(H,V).find := by
  islossless
  apply @A_ll _ ⟨by fp_finite,by fp_disjoint⟩ _ ⟨by fp_finite,by fp_disjoint⟩
  all_goals first | assumption | (islossless <;> assumption)

end
end MLKEM.Security.Specification.FO_UU
