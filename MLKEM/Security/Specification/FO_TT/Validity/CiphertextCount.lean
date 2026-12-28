import MLKEM.Security.Specification.FO_TT.Validity.CiphertextValidity
import MLKEM.Security.Specification.Gaudi.HoareAnd
import GaudisCrypt.Logic.ECHoareCallOracles

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

noncomputable abbrev validityVars : Finset VariableName := by
  ec_region RO.RO.m, RO.FRO.m, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc, CountO.c_h, CountO.c_cvo,
    CountO.c_pco, Gm.m, Gm.r, Gm.log, Gm.bad_corr, Hybrid0.Count.c, Hybrid0.HybOrcl.l,
    Hybrid0.HybOrcl.l0

section
variable (A : PKEROM.PCVA_ADV) [Module.Declared A validityVars]
variable (Z : Module.Varset) [Module.Declared Z validityVars]

variable [Countable ciphertext]

set_option maxHeartbeats 500000 in
/-- Every hybrid call is made inside a ciphertext validity call.
The other two procedures leave both counters unchanged. -/
theorem G0_calls
    (A_count : PCVACount(A, Z)) :
    hoare[ Hybrid0.Rn(Orclb,G0).main : True ==> §Hybrid0.Count.c ≤ qV ] := by
  -- EC: proc. inline 2.
  hoare_proc
  stmt_inline 1
  stmt_wp
  -- EC: conseq (_ : Count.c <= CountO.c_cvo) (_: CountO.c_cvo <= qV); 1: smt().
  hoare_conseq (: _ ==> §Hybrid0.Count.c ≤ §CountO.c_cvo)
    (: _ ==> §CountO.c_cvo ≤ qV)
  case post => rintro _ _ _ _ ⟨h,h'⟩; exact le_trans h h'
  · -- EC: wp; call (: Count.c <= CountO.c_cvo).
    hoare_call (: §Hybrid0.Count.c ≤ §CountO.c_cvo)
    · hoare_proc; stmt_inline*; hoare_auto; ec_progress
    · hoare_proc; stmt_inline*; hoare_auto; ec_progress
    · hoare_proc; stmt_inline*; hoare_auto; ec_progress
    · stmt_inline*; hoare_auto; ec_progress
  · -- EC: wp; call (A_count (<:G0(Orclb, OrclCount(O)).H) (<: G0(Orclb, OrclCount(O)).O)).
    have H := A_count((H(G0.RO(Orclb))), (G0.O(Orclb,Hybrid0.OrclCount(Hybrid0.R(Orclb)))))
    hoare_call H
    stmt_inline*; hoare_auto

end
end MLKEM.Security.Specification.FO_TT
