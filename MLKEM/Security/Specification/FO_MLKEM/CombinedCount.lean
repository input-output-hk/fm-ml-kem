import MLKEM.Security.Specification.FO_MLKEM.CombinedHash
import MLKEM.Security.Specification.FO_UU.CCA.CCACounter
import MLKEM.Security.Specification.Gaudi.HoareAnd
import MLKEM.Security.Specification.FO_UU.Oracles.RejectionGames
import GaudisCrypt.Logic.ECHoareCallOracles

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

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

@[fp_bound] theorem fvP_BH : FVP.fvP BH ≤ B1x2.hash.footprint ⊔ RO.RO.m.footprint := by
  fp_module (Lens.pair B1x2.hash RO.RO.m)

@[fp_bound] theorem fvP_CountK : FVP.fvP CountK ≤ CountH.c_h.footprint := by
  fp_module CountH.c_h

@[fp_bound] theorem fvP_CountHx2 : FVP.fvP CountHx2 ≤
    CountHx2.c_ht.footprint ⊔ CountHx2.c_hu.footprint := by
  fp_module (Lens.pair CountHx2.c_ht CountHx2.c_hu)

abbrev KDec := KEM.CCA_ORC (ciphertext := ciphertext) (key := key)
theorem product_dout_ll {x : plaintext × pkhash} : is_lossless (RO.dout x) :=
  dprod_ll dkey_ll randd_ll

variable [Countable ciphertext] [Countable pkhash]
section
declare module A <: KEMROM.CCA_ADV {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu} with glob RA
declare module H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-CountH.c_h,-RA}
declare module O <: KDec
  {-CountHx2.c_ht,-CountHx2.c_hu,-CountH.c_h,-RA}

theorem countB1x2 (qHK : ℤ) (qt : qHT = qHK) (qu : qHU = qHK)
    (A_count : ∀ (H0 <: KHash {-CountH.c_h,-RA}),
      ∀ (D <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountH.c_h,-RA}),
      hoare[ A(CountK(H0),D).guess : §CountH.c_h = 0 ==> §CountH.c_h ≤ qHK ]) :
    hoare[ B1x2(CountHx2(H),O).guess :
        §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ] := by
  -- EC: proc;inline *;sp.
  hoare_proc; stmt_inline*
  hoare_conseq (: _ ==> (§CountHx2.c_ht ≤ §CountH.c_h ∧ §CountHx2.c_hu ≤ §CountH.c_h) ∧
    §CountH.c_h ≤ qHK)
  case post => rintro _ _ _ _ ⟨⟨t,u⟩,h⟩; exact ⟨by linarith,by linarith⟩
  apply hoare_and
  · -- EC: proc(CountHx2.c_ht <= CountH.c_h /\ CountHx2.c_hu <= CountH.c_h).
    hoare_call (: §CountHx2.c_ht ≤ §CountH.c_h ∧ §CountHx2.c_hu ≤ §CountH.c_h)
    · hoare_proc_to_stmt
      hoare_call (: True ==> True) / CountH.c_h, CountHx2.c_ht, CountHx2.c_hu
      all_goals first | exact hoareProc_true _ | ec_auto
    · hoare_proc; stmt_inline*; stmt_wp; hoare_seq 6 :
        (§CountHx2.c_ht ≤ §CountH.c_h ∧ §CountHx2.c_hu ≤ §CountH.c_h)
      · ec_auto
      · stmt_sp; stmt_if
        · -- EC: case(x.`2 = pkh B1x2._pk).
          stmt_wp; hoare_call (: True ==> True) / CountH.c_h, CountHx2.c_ht, CountHx2.c_hu
          stmt_wp; hoare_call (: True ==> True) / CountH.c_h, CountHx2.c_ht, CountHx2.c_hu
          ec_auto; ec_progress
        · ec_auto; ec_progress
    · ec_auto
  · have h := @A_count (BH(CountHx2(H))) ⟨by fp_finite,by fp_disjoint⟩ O ⟨by fp_finite,by fp_disjoint⟩
    hoare_call h
    ec_auto

end
section
declare module A <: KEMROM.CCA_ADV {-B1x2.hash, -CountH.c_h, -RO.RO.m, -CountHx2.c_ht, -CountHx2.c_hu} with glob RA
declare module H <: KEMROMx2.POracle_x2 {-RA}
declare module O <: KDec {-RA}

theorem B1x2_ll (od : islossless O.dec) (h1 : islossless H.get1) (h2 : islossless H.get2)
    (A_ll : ∀ (H0 <: KHash {-RA}), ∀ (D <: KDec {-RA}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) :
    islossless B1x2(H,O).guess := by
  -- EC: proc;call(:true).
  islossless
  apply @A_ll _ ⟨by fp_finite,by fp_disjoint⟩ _ ⟨by fp_finite,by fp_disjoint⟩
  · exact od
  -- Prove the hash call separately before stepping over the counter update.
  · have bh : islossless BH(H).get := by
      phoare_proc
      phoare_seq_lossless 1 : (True)
      · stmt_inline*; phoare_auto; intro x; exact product_dout_ll
      · islossless <;> assumption
    phoare_proc; stmt_wp; phoare_call bh; phoare_auto

end
end MLKEM.Security.Specification.FO_UU
