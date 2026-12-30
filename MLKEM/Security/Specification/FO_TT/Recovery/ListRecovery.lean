import GaudisCrypt.Logic.ECSeqHoare
import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeQuery

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

section
variable (A : PKEROM.PCVA_ADV) [Module.Declared A listVars]
variable (Z : Module.Varset) [Module.Declared Z listVars]

variable [Countable ciphertext]

theorem AdvOWL_size
    (A_count : PCVACount(A, Z)) :
    hoare[ AdvOWL_query(A).find : True ==> ((§res).length : ℤ) ≤ qH + qP ] := by
  -- EC: proc;inline *;rnd;conseq (:_ ==> card (fdom RO.RO.m) <= qH + qP).
  hoare_proc; stmt_inline 0; stmt_inline 0
  hoare_seq 9 : (((FMap.fdom §RO.RO.m).card : ℤ) ≤ qH + qP)
  · hoare_call (G3_count A_count)
    stmt_inline*; hoare_auto; ec_prep; grind
  · hoare_auto; ec_prep; simp [FSet.elems]; assumption

-- Three layers of calls around the list adversary and the final dummy sample.
set_option maxHeartbeats 600000 in
theorem G3_list (mem : VariableAssignment) (hn : 0 < qH + qP) :
    Pr[ G3(A).main () @ &mem :
      dec (§PKEROM.OW_PCVA.sk).2 §PKEROM.OW_PCVA.cc = some §Gm.m ∧
      FMap.dom §RO.RO.m §Gm.m ] ≤
    Pr[ Base.OWL_CPA(BasePKE,AdvOWL_query(A)).main () @ &mem :
      §Base.OWL_CPA.m ∈ §Base.OWL_CPA.l ] := by
  -- EC: byequiv => //. proc;inline *;wp;rnd{1}.
  byequiv
  equiv_proc
  stmt_inline{2} 2; stmt_inline{2} 2; stmt_inline{2} 2
  stmt_wp
  equiv_rnd{2}
  -- EC: call(_: ={OW_PCVA.cc, RO.RO.m} /\ OWL_CPA.m{1} = Gm.m{2} /\ O_AdvOW.pk{1} = O_AdvOW.pk{2}).
  equiv_call (_ : ={glob A} ∧ ={RO.RO.m, PKEROM.OW_PCVA.cc, O_AdvOW.pk} ∧
    §Gm.m{1} = §Base.OWL_CPA.m{2})
  · equiv_proc; stmt_inline*; equiv_auto
  · equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    equiv_auto; ec_prep; grind
  · equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    equiv_auto; ec_close
  stmt_inline*; equiv_auto; ec_prep
  have hr := dinter_ll 0 (qH + qP - 1) (by omega)
  rw [is_lossless_iff_expected] at hr
  simp [FSet.elems, FMap.mem_fdom]; grind

end
end MLKEM.Security.Specification.FO_TT
