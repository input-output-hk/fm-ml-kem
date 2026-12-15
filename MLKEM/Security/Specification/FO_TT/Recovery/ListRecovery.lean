import GaudisCrypt.Logic.ECSeqHoare
import MLKEM.Security.Specification.FO_TT.Recovery.ChallengeQuery

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc, -Orclb1.bad, -H_bad_.c,
  -Base.OWL_CPA.pk, -Base.OWL_CPA.sk, -Base.OWL_CPA.m, -Base.OWL_CPA.cc, -Base.OWL_CPA.l,
  -Base.OWvsIND.Bowl.m0, -Base.OWvsIND.Bowl.m1, -Base.OWvsIND.Bowl.pk, -Base.OWvsIND.Bowl.l,
  -Base.BOWp.m''} with glob RA

variable [Countable ciphertext]

theorem AdvOWL_size
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ]) :
    hoare[ AdvOWL_query(A).find : True ==> ((§res).length : ℤ) ≤ qH + qP ] := by
  -- EC: proc;inline *;rnd;conseq (:_ ==> card (fdom RO.RO.m) <= qH + qP).
  hoare_proc; stmt_inline 0; stmt_inline 0
  hoare_seq 9 : (((FMap.fdom §RO.RO.m).card : ℤ) ≤ qH + qP)
  · hoare_call (G3_count A_count)
    stmt_inline*; ec_auto; ec_prep; grind
  · ec_auto; ec_prep; simp [FSet.elems]; assumption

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
  equiv_call (_ : ={RO.RO.m, PKEROM.OW_PCVA.cc, O_AdvOW.pk} ∧
    §Gm.m{1} = §Base.OWL_CPA.m{2})
  · equiv_proc; stmt_inline*; ec_auto
  · equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
    ec_auto; ec_prep; grind
  · equiv_proc; stmt_inline*; stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
    ec_auto; ec_prep
  stmt_inline*; ec_auto; ec_prep
  have hr := dinter_ll 0 (qH + qP - 1) (by omega)
  rw [is_lossless_iff_expected] at hr
  simp [FSet.elems, FMap.mem_fdom]; grind

end
end MLKEM.Security.Specification.FO_TT
