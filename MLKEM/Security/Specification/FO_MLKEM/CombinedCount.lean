import MLKEM.Security.Specification.FO_MLKEM.CombinedHash
import MLKEM.Security.Specification.FO_UU.CCA.CCACounter
import MLKEM.Security.Specification.Gaudi.HoareAnd
import MLKEM.Security.Specification.FO_UU.Oracles.RejectionGames
import GaudisCrypt.Logic.ECHoareCallOracles

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll

variable {pkhash : Type} [Inhabited pkhash] (pkh : pkey → pkhash)

abbrev KDec := KEM.CCA_ORC (ciphertext := ciphertext) (key := key)

theorem product_dout_ll {x : plaintext × pkhash} : is_lossless (RO.dout x) :=
  dprod_ll dkey_ll randd_ll

/-- Split the counted hash at its two oracle calls, before instantiating
the oracles with the reductions from MLWE_PKE_Hash.ec. -/
theorem counted_hash_ll {H : KEMROMx2.POracle_x2}
    (h1 : islossless H.get1) (h2 : islossless H.get2) :
    islossless CountK(BH(H)).get := by
  have bh : islossless BH(H).get := by
    phoare_proc
    phoare_seq_lossless 1 : (True)
    · stmt_inline*; phoare_auto; exact dprod_ll dkey_ll randd_ll
    · islossless <;> assumption
  phoare_proc; stmt_wp; phoare_call bh; phoare_auto

noncomputable abbrev combinedVars : Finset VariableName := by
  ec_region B1x2.hash, CountH.c_h, RO.RO.m, CountHx2.c_ht, CountHx2.c_hu

variable [Countable ciphertext]

section
variable [Countable pkhash]
variable (A : KEMROM.CCA_ADV) [Module.Declared A combinedVars]
variable (Z : Module.Varset) [Module.Declared Z combinedVars]
declare module H <: KEMROMx2.POracle_x2 {-CountHx2.c_ht,-CountHx2.c_hu,-CountH.c_h,-A,-Z}
declare module O <: KDec
  {-CountHx2.c_ht,-CountHx2.c_hu,-CountH.c_h,-A,-Z}

theorem countB1x2 (qHK : ℤ) (qt : qHT = qHK) (qu : qHU = qHK)
    (A_count : ∀ (H0 <: KHash {-CountH.c_h,-A,-Z}),
      ∀ (D <: (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {-CountH.c_h,-A,-Z}),
      hoare[ A(CountK(H0),D).guess : §CountH.c_h = 0 ==> §CountH.c_h ≤ qHK ]) :
    hoare[ B1x2(CountHx2(H),O).guess :
        §CountHx2.c_ht = 0 ∧ §CountHx2.c_hu = 0 ==>
        §CountHx2.c_ht ≤ qHT ∧ §CountHx2.c_hu ≤ qHU ] := by
  -- EC: proc;inline *;sp.
  hoare_proc; stmt_inline*
  -- EC: conseq(: CountHx2.c_ht <= CountH.c_h /\ CountHx2.c_hu <= CountH.c_h ==> ...)
  -- EC: (A_count (<:B1x2(A, CountHx2(RO), O).BH) (<:O));1,2: smt().
  hoare_conseq (: _ ==> §CountHx2.c_ht ≤ §CountH.c_h ∧ §CountHx2.c_hu ≤ §CountH.c_h)
    (: _ ==> §CountH.c_h ≤ qHK)
  case post => rintro _ _ _ _ ⟨⟨t,u⟩,h⟩; exact ⟨by linarith,by linarith⟩
  · -- EC: proc(CountHx2.c_ht <= CountH.c_h /\ CountHx2.c_hu <= CountH.c_h).
    hoare_call (: §CountHx2.c_ht ≤ §CountH.c_h ∧ §CountHx2.c_hu ≤ §CountH.c_h)
    · hoare_proc_to_stmt
      hoare_call (: True ==> True) / CountH.c_h, CountHx2.c_ht, CountHx2.c_hu; hoare_auto
    · hoare_proc; stmt_inline*; stmt_wp; hoare_seq 6 :
        (§CountHx2.c_ht ≤ §CountH.c_h ∧ §CountHx2.c_hu ≤ §CountH.c_h)
      · hoare_auto
      · stmt_sp; stmt_if
        · -- EC: case(x.`2 = pkh B1x2._pk).
          stmt_wp; hoare_call (: True ==> True) / CountH.c_h, CountHx2.c_ht, CountHx2.c_hu
          stmt_wp; hoare_call (: True ==> True) / CountH.c_h, CountHx2.c_ht, CountHx2.c_hu
          hoare_auto; ec_progress
        · hoare_auto; ec_progress
    · hoare_auto
  · have h := A_count(BH(CountHx2(H)), O)
    hoare_call h
    hoare_auto

end

section
variable (A : KEMROM.CCA_ADV) [Module.Declared A combinedVars]
variable (Z : Module.Varset) [Module.Declared Z combinedVars]
declare module H <: KEMROMx2.POracle_x2 {-A,-Z}
declare module O <: KDec {-A,-Z}

theorem B1x2_ll (od : islossless O.dec) (h1 : islossless H.get1) (h2 : islossless H.get2)
    (A_ll : ∀ (H0 <: KHash {-A,-Z}), ∀ (D <: KDec {-A,-Z}),
      islossless D.dec → islossless H0.get → islossless A(H0,D).guess) :
    islossless B1x2(H,O).guess := by
  -- EC: proc;call(:true).
  islossless
  apply A_ll((_), (_))
  · exact od
  · exact counted_hash_ll h1 h2

end
end MLKEM.Security.Specification.FO_UU
