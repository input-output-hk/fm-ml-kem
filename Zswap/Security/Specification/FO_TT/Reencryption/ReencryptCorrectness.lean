import Zswap.Security.Specification.FO_TT.Reencryption.ReencryptLog
import Zswap.Security.Specification.FO_TT.Reencryption.ReencryptBound
import Zswap.Security.Specification.FO_TT.Reencryption.ReencryptOracle
import GaudisCrypt.Logic.ECHoareCallOracles
import GaudisCrypt.Logic.ECEcallEquiv

set_option ec.strict true
namespace Zswap.Security.Specification.FO_TT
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
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0}

variable [Countable ciphertext]
attribute [local ec_random] kg_ll dplaintext_ll randd_ll dout_ll

theorem G2_corr_call :
    equiv[ A(CountH(H(RO.RO.asRO)),CountO(G2_O(RO.RO.asRO))).find (pk,c) ~
      A(CountH(H(RO.RO.asRO)),CountO(G2_O(RO.RO.asRO))).find (pk,c) :
      ={arg} ∧ ={glob A} ∧ ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2} ==>
      ={res} ∧ ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2} ] := by
  equiv_proc_to_stmt
  equiv_call (_ : ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2})
  · exact G2_corr_cvo
  · exact G2_corr_pco
  · exact G2_corr_get
  ec_auto

/-- The state bound of the validity oracle includes read-only globals.
Make their preservation explicit using the three oracle Hoare rules. -/
theorem G2_corr_key (e : randomness → pkey → plaintext → ciphertext) (key : pkey × skey) :
    hoare[ A(CountH(H(RO.RO.asRO)),CountO(G2_O(RO.RO.asRO))).find :
      §PKEROM.OW_PCVA.sk = key ∧ §PKEROM.OW_PCVA.cc = e §Gm.r key.1 §Gm.m ==>
      §PKEROM.OW_PCVA.sk = key ∧ §PKEROM.OW_PCVA.cc = e §Gm.r key.1 §Gm.m ] := by
  hoare_proc_to_stmt
  hoare_call (: §PKEROM.OW_PCVA.sk = key ∧ §PKEROM.OW_PCVA.cc = e §Gm.r key.1 §Gm.m)
  · hoare_proc; stmt_inline*; ec_auto
  · hoare_proc; stmt_inline*; ec_auto
  · hoare_proc; stmt_inline*; ec_auto
  · ec_auto

theorem G2_corr_key_call (key : pkey × skey) :
    equiv[ A(CountH(H(RO.RO.asRO)),CountO(G2_O(RO.RO.asRO))).find (pk,c) ~
      A(CountH(H(RO.RO.asRO)),CountO(G2_O(RO.RO.asRO))).find (pk,c) :
      (={arg} ∧ ={glob A} ∧ ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2}) ∧
        (§PKEROM.OW_PCVA.sk{2} = key ∧ §PKEROM.OW_PCVA.cc{2} = enc §Gm.r{2} key.1 §Gm.m{2}) ==>
      (={res} ∧ ={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2}) ∧
        (§PKEROM.OW_PCVA.sk{2} = key ∧ §PKEROM.OW_PCVA.cc{2} = enc §Gm.r{2} key.1 §Gm.m{2}) ] :=
  prhlProc_and_hoare_right G2_corr_call (G2_corr_key enc key)

-- The invariant couples seven shared variables and the two local key components.
set_option maxHeartbeats 1200000 in
theorem G2_correctness (mem : VariableAssignment) :
    Pr[ G2.main () @ &mem : §Gm.bad_corr ≠ none ] ≤
    Pr[ PKEROM.Correctness_Adv(RO.RO.asRO,TT,AdvCorr).main () @ &mem : §res ] := by
  -- EC: byequiv => //; proc. inline{2} 3.
  byequiv (_ : ={glob A} ==> (§Gm.bad_corr{1} ≠ none → §res{2} = true))
  equiv_proc; stmt_inline{2} 2
  -- EC: seq 11 13 : ...
  equiv_seq 11 13 : (={RO.RO.m, Gm.log, Gm.m, Gm.r, Gm.bad_corr, PKEROM.OW_PCVA.sk, PKEROM.OW_PCVA.cc} ∧
      inv_G2_corr §Gm.log{2} §RO.RO.m{2} §PKEROM.OW_PCVA.sk{2} §Gm.bad_corr{2} §Gm.m{2} §Gm.r{2} ∧
      §pk{2} = (§PKEROM.OW_PCVA.sk{2}).1 ∧ §PKEROM.OW_PCVA.sk{2} = §sk{2} ∧ §m{2} = oget §Gm.bad_corr{2})
  · -- EC: wp; call (: ... inv_G2_corr ...).
    stmt_wp
    equiv_ecall (G2_corr_key_call §sk{2})
    stmt_inline*
    stmt_wp; equiv_rnd
    simp (disch := fp_disjoint) only [RO.RO.m, touched_set_of_le_compl]
    ec_auto; intros
    simp only [FMap.mem_empty]
    constructor
    · simp [inv_G2_corr,incl,oget,FMap.mem_empty]; assumption
    · rintro r g u f fg ff ⟨⟨eq,eqs,hInv⟩,key,hcc⟩
      have := inv_G2_corr.mark hInv hInv.2.1
      grind
  · -- EC: case: (Gm.bad_corr{1} <> None).
    equiv_case (§Gm.bad_corr{1} ≠ none)
    · stmt_inline*; stmt_wp; stmt_sp
      stmt_rcondf{2} 2
      · intro σ; ec_auto; ec_prep
        rename_i hb inv
        obtain ⟨m,hm⟩ := Option.ne_none_iff_exists'.mp hb
        obtain ⟨r,hr,_⟩ := inv.2.2 m hm
        simp [hm,oget,FMap.domE,hr]
      -- EC: swap{2} 5 8; sp; if{2}; auto => /> /#.
      stmt_swap{2} 1 7
      stmt_sp; stmt_if{2} <;> ec_auto <;> ec_prep
      · rename_i hb inv _
        obtain ⟨m,hm⟩ := Option.ne_none_iff_exists'.mp hb
        obtain ⟨r,hr,hd⟩ := inv.2.2 m hm
        simp [hm,hr,oget,(is_lossless_iff_expected _).mp randd_ll]
        grind
      · simp [(is_lossless_iff_expected _).mp randd_ll]
    · -- EC: conseq (:true); 1: smt().
      have hdec : islossless TT(RO.RO.asRO).dec := by islossless
      have henc : islossless TT(RO.RO.asRO).enc := by islossless
      equiv_call{2} hdec
      equiv_call{2} henc
      ec_auto; ec_progress

end
end Zswap.Security.Specification.FO_TT
