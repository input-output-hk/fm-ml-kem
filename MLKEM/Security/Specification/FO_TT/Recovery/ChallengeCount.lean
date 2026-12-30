import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeGame
import GaudisCrypt.Logic.ECHoareCallOracles

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

noncomputable abbrev queryVars : Finset VariableName :=
  validityVars ∪ (by
    ec_region O_AdvOW.pk, Base.OW_CPA.pk, Base.OW_CPA.sk, Base.OW_CPA.m, Base.OW_CPA.m',
      Base.OW_CPA.cc)

theorem RO_count (c : ℤ) :
    equiv[ RO.RO.get (x) ~ RO.RO.get (x) :
      ={x,RO.RO.m} ∧ ((FMap.fdom §RO.RO.m{1}).card : ℤ) = c ==>
      ={res,RO.RO.m} ∧ ((FMap.fdom §RO.RO.m{1}).card : ℤ) ≤ c + 1 ] := by
  -- EC: proc; auto => /> &2 r; rewrite fdom_set fcardU fcard1; smt(fcard_ge0).
  equiv_proc; equiv_auto; ec_prep; split
  · apply card_set_bnd
  · omega

section
variable (A : PKEROM.PCVA_ADV) [Module.Declared A queryVars]
variable (Z : Module.Varset) [Module.Declared Z queryVars]

variable [Countable ciphertext]

theorem G3_count
    (A_count : PCVACount(A, Z)) :
    hoare[ A(AdvH,AdvV).find :
      §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ∧ §RO.RO.m = FMap.empty ==>
      §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ∧
        ((FMap.fdom §RO.RO.m).card : ℤ) ≤ qH + qP ] := by
  -- EC: conseq (: card (fdom RO.RO.m) <= CountO.c_h + CountO.c_pco ==> ...)
  hoare_proc_to_stmt
  hoare_conseq (: _ ==> ((FMap.fdom §RO.RO.m).card : ℤ) ≤ §CountO.c_h + §CountO.c_pco)
    (: _ ==> §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP)
  case post =>
    rintro _ _ _ _ ⟨le,h,v,p⟩
    exact ⟨h,v,p,le.trans (add_le_add h p)⟩
  · hoare_call (: ((FMap.fdom §RO.RO.m).card : ℤ) ≤ §CountO.c_h + §CountO.c_pco)
    · hoare_proc; stmt_inline*; hoare_auto
    · hoare_proc; stmt_inline*; hoare_auto; ec_prep
      split
      · exact le_trans (card_set_bnd ..) (by omega)
      · omega
    · hoare_proc; stmt_inline*; hoare_auto; ec_prep
      split
      · exact le_trans (card_set_bnd ..) (by omega)
      · omega
    · hoare_auto; ec_prep; simp
  · have H := A_count(RO.RO.asRO, O_AdvOW)
    hoare_call H
    hoare_auto

end
end MLKEM.Security.Specification.FO_TT
