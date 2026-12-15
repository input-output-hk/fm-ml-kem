import MLKEM.Security.Specification.Gaudi.GameTactics
import GaudisCrypt.Logic.ModuleFootprint
import MLKEM.Security.Specification.Games.PKE_ROM
import MLKEM.Security.Specification.Gaudi.Events
import GaudisCrypt.Logic.ECCallOneSided
import GaudisCrypt.Logic.ECCallFrame
import GaudisCrypt.Logic.PHoareSeq

/-! PKE_ROM.ec, theory PKE, ow_perfect and OWvsIND.
Use Gaudi's pRHL and pHL tactics throughout. The module restrictions
refer to the corresponding slots from the clone of PKE. -/

attribute [local simp] GaudisCrypt.swap_global_result
set_option ec.strict true
namespace MLKEM.Security.Specification.PKE
open GaudisCrypt GaudisCrypt.EC
open scoped Classical
variable {pkey skey plaintext ciphertext : Type}
  [Inhabited pkey] [Inhabited skey] [Inhabited plaintext] [Inhabited ciphertext]
  (cloneName : String) (params : Params (plaintext := plaintext)) [Fintype plaintext]

section
declare module S <: Scheme {-BOWp.m'', -OW_CPA.pk, -OW_CPA.sk, -OW_CPA.m, -OW_CPA.cc, -OW_CPA.m'}
declare module A <: OW_CPA_ADV {-S, -BOWp.m'', -OW_CPA.pk, -OW_CPA.sk, -OW_CPA.m, -OW_CPA.cc, -OW_CPA.m'}

-- Inline calls and compare the resulting three pairs of games.
/-- EC's ow_perfect. Discharge the trailing decryption with its losslessness
and frame in place of splitting off the suffix. In the correctness game,
match the final decryption first. Gaudi's call/call swap requires local
destinations, whereas both results here are stored in globals. -/
theorem ow_perfect (m : VariableAssignment) (A_ll : islossless A.find)
    (_Senc_ll : islossless S.enc) (Sdec_ll : islossless S.dec) :
    |Pr[ OW_CPA(S,A).main () @ &m : §res ] -
      Pr[ OW_CPA(S,A).main_perfect () @ &m : §res ]| ≤
      Pr[ Correctness_Adv(S,BOWp(S,A)).main () @ &m : §res ] := by
  -- EC: Pr[OW_CPA(S, A).main_perfect() @ &m : res] =
  -- EC:   Pr[ BOWp(S,A).main() @ &m : Some OW_CPA.m = OW_CPA.m' ].
  have perf : Pr[ OW_CPA(S,A).main_perfect () @ &m : §res ] =
      Pr[ (Module.app (Module.app BOWp.main S) A) () @ &m : some §OW_CPA.m = §OW_CPA.m' ] := by
    byequiv
    equiv_proc; stmt_inline*
    -- EC: proc;inline *; seq 4 6 : #post; last by conseq />;islossless.
    equiv_call{2} Sdec_ll / OW_CPA.m, OW_CPA.m'
    equiv_call (_ : True); equiv_call (_ : True)
    equiv_rnd; stmt_wp; equiv_call (_ : True)
    ec_auto; ec_progress; exact eq_comm
  -- EC: Pr[OW_CPA(S, A).main() @ &m : res] =
  -- EC:   Pr[ BOWp(S,A).main() @ &m : if OW_CPA.m' = None then false else BOWp.m'' = OW_CPA.m'].
  have real : Pr[ OW_CPA(S,A).main () @ &m : §res ] =
      Pr[ (Module.app (Module.app BOWp.main S) A) () @ &m :
        if §OW_CPA.m' = none then False else §BOWp.m'' = §OW_CPA.m' ] := by
    byequiv
    equiv_proc; stmt_inline*
    -- EC: by call(:true);wp;call(:true);wp;call(:true);rnd;wp;call(:true);auto.
    stmt_wp
    equiv_call (_ : True); stmt_wp; equiv_call (_ : True)
    equiv_call (_ : True); equiv_rnd; stmt_wp; equiv_call (_ : True)
    ec_auto; ec_progress
    all_goals grind [cases Option]
  -- EC: Pr[Correctness_Adv(S, BOWp(S, A)).main() @ &m : res] =
  -- EC:   Pr[ BOWp(S,A).main() @ &m : res ].
  have corr : Pr[ Correctness_Adv(S,BOWp(S,A)).main () @ &m : §res ] =
      Pr[ (Module.app (Module.app BOWp.main S) A) () @ &m : §res ] := by
    byequiv
    equiv_proc; stmt_inline*
    -- EC: proc;inline *. swap {2} 6 1. call{2}(:true ==> true).
    equiv_call (_ : True)
    equiv_call{2} A_ll / OW_CPA.m, OW_CPA.cc, glob S
    equiv_call (_ : True)
    stmt_wp; equiv_rnd; stmt_wp; equiv_call (_ : True)
    ec_auto; ec_close
  rw [perf,real,corr]
  -- EC: byequiv : (res) => //. proc;inline *.
  -- EC: by do 3!(call(:true));rnd;wp;call(:true);auto => />.
  byequiv_bad
  equiv_proc; stmt_inline*
  iterate 3 equiv_call (_ : True)
  equiv_rnd; stmt_wp; equiv_call (_ : True)
  ec_auto; ec_progress

end

namespace OWvsIND

@[fp_bound] theorem bowl_bound : FVP.fvP Bowl ≤
    (Lens.pair Bowl.m0 (Lens.pair Bowl.m1 (Lens.pair Bowl.pk Bowl.l))).footprint := by
  fp_module (Lens.pair Bowl.m0 (Lens.pair Bowl.m1 (Lens.pair Bowl.pk Bowl.l)))

section
declare module S <: Scheme {-Bowl.m0, -Bowl.m1, -Bowl.pk, -Bowl.l, -BOWp.m'', -OWL_CPA.pk, -OWL_CPA.sk,
  -OWL_CPA.m, -OWL_CPA.cc, -OWL_CPA.l}
declare module A <: OWL_CPA_ADV {-S, -BOWp.m'', -OWL_CPA.pk, -OWL_CPA.sk,
  -OWL_CPA.m, -OWL_CPA.cc, -OWL_CPA.l, -Bowl.m0, -Bowl.m1, -Bowl.pk, -Bowl.l}

local instance : Module.Declared (Bowl(A)) (FVP.fvP S).glob :=
  ⟨by fp_finite, by fp_disjoint⟩

attribute [local ec_random] dplaintext_ll

def bad (l : List plaintext) (m0 m1 : plaintext) := m0 ∈ l ↔ m1 ∈ l

-- Repeated inlining and footprint checks in the game comparisons.
set_option maxHeartbeats 600000 in
/-- EC's ow_ind_l, the list-returning reduction used by FO_TT. The
restriction lists name the same module variables explicitly. Each Aux
comparison uses the same call sequence, and the original upper bound is
over the integers, including MAX = 0. -/
theorem ow_ind_l (m : VariableAssignment) (MAX : ℤ)
    (max_ge0 : 0 ≤ MAX) (kg_ll : islossless S.kg) (enc_ll : islossless S.enc)
    (_dec_ll : islossless S.dec) (A_ll : islossless A.find)
    (maxsize : hoare[ A.find : True ==> ((§res).length : ℤ) ≤ MAX ]) :
    Pr[ OWL_CPA(S,A).main () @ &m : §OWL_CPA.m ∈ §OWL_CPA.l ] ≤
      2 * ((MAX : ℝ) * eps_msg + |Pr[ CPA(S,Bowl(A)).main () @ &m : §res ] - 1/2|) := by
  -- EC: rewrite RField.mulrDr -(pr_CPA_LR S (Bowl(A)) &m kg_ll enc_ll); 1,2: by islossless.
  rw [mul_add, ← pr_CPA_LR (Bowl(A)) m kg_ll enc_ll]
  case choose_ll => islossless
  case guess_ll => islossless; exact A_ll
  -- EC: by rewrite Pr[mu_split bad (glob Bowl)] => /#.
  have splitL : Pr[ CPA_L(S,Bowl(A)).main () @ &m : §res ] =
      Pr[ CPA_L(S,Bowl(A)).main () @ &m : §res ∧ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] +
      Pr[ CPA_L(S,Bowl(A)).main () @ &m : §res ∧ ¬ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] := by
    exact Pr_mu_split _ _ _ _ (fun _ g => bad (Bowl.l.get g) (Bowl.m0.get g) (Bowl.m1.get g))
  -- EC: by rewrite Pr[mu_split bad (glob Bowl)] => /#.
  have splitR : Pr[ CPA_R(S,Bowl(A)).main () @ &m : §res ] =
      Pr[ CPA_R(S,Bowl(A)).main () @ &m : §res ∧ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] +
      Pr[ CPA_R(S,Bowl(A)).main () @ &m : §res ∧ ¬ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] := by
    exact Pr_mu_split _ _ _ _ (fun _ g => bad (Bowl.l.get g) (Bowl.m0.get g) (Bowl.m1.get g))
  rw [splitL, splitR]
  -- EC: byequiv (: ={glob A,glob S, Bowl.l} ==> (res /\ bad (glob Bowl)){1} <=>
  -- EC:                   (res /\ bad (glob Bowl)){2}) => //.
  have same :
      Pr[ CPA_L(S,Bowl(A)).main () @ &m : §res ∧ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] =
      Pr[ CPA_R(S,Bowl(A)).main () @ &m : §res ∧ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] := by
    byequiv
    equiv_proc
    equiv_seq 2 2 : (={glob A} ∧ ={glob S} ∧ ={pk,sk,Bowl.pk,Bowl.l} ∧
      §Bowl.m0{1} = §Bowl.m1{2} ∧ §Bowl.m1{1} = §Bowl.m0{2} ∧ §Bowl.pk{1} = §pk{1} ∧
      §Bowl.m0{1} = §m0{1} ∧ §Bowl.m1{1} = §m1{1} ∧
      §Bowl.m0{2} = §m0{2} ∧ §Bowl.m1{2} = §m1{2})
    -- EC: 1: by inline *; swap {1} 4 1;auto;call(_: true); auto.
    · stmt_inline*; stmt_swap{1} 4 1; ec_auto; equiv_call (_ : True); ec_auto
    -- EC: by inline *;wp;call(_: true);rnd;wp;call(_:true);auto => /> /#.
    · stmt_inline*; stmt_wp; equiv_call (_ : True); equiv_rnd; stmt_wp; equiv_call (_ : True)
      ec_auto; ec_progress
      all_goals simp_all [bad]
  rw [same]
  have H :
      |Pr[ OWL_CPA(S,A).main () @ &m : §OWL_CPA.m ∈ §OWL_CPA.l ] -
        Pr[ Aux(S,A).main1 () @ &m : §res ∧ ¬ bad §Bowl.l §Bowl.m0 §Bowl.m1 ]| ≤
      Pr[ Aux(S,A).main1 () @ &m : §Bowl.m0 ∈ §Bowl.l ] := by
    have e : Pr[ OWL_CPA(S,A).main () @ &m : §OWL_CPA.m ∈ §OWL_CPA.l ] =
        Pr[ Aux(S,A).main1 () @ &m : §Bowl.m1 ∈ §Bowl.l ] := by
      byequiv
      equiv_proc
      -- EC: by wp;call(:true); rnd{2};call(:true);rnd;rnd{2};wp;call(_: true);auto => />.
      equiv_call (_ : True)
      equiv_rnd{2}
      equiv_call (_ : True)
      equiv_rnd
      equiv_rnd{2}
      stmt_wp
      equiv_call (_ : True)
      ec_auto; ec_progress
      all_goals first | exact (is_lossless_iff_expected _).mp dplaintext_ll | exact (is_lossless_iff_expected _).mp dbool_ll
    -- EC: byequiv : (Bowl.m0 \in Bowl.l) => //.
    rw [e]
    byequiv_bad
    equiv_proc
    equiv_call (_ : True); equiv_rnd; equiv_call (_ : True)
    equiv_rnd; equiv_rnd; stmt_wp; equiv_call (_ : True)
    ec_auto; ec_progress
    all_goals simp_all [bad]
  -- EC: have H0 :
  -- EC:    Pr[CPA_L(S, Bowl(A)).main() @ &m : res /\ ! bad (glob Bowl)] <= MAX%r * eps_msg.
  have H0 : Pr[ CPA_L(S,Bowl(A)).main () @ &m : §res ∧ ¬ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] ≤
      (MAX : ℝ) * eps_msg := by
    have e : Pr[ CPA_L(S,Bowl(A)).main () @ &m : §res ∧ ¬ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] =
        Pr[ Aux(S,A).main0 () @ &m : §res ∧ ¬ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] := by
      byequiv
      equiv_proc; stmt_inline*; stmt_wp
      equiv_call (_ : True); equiv_rnd; stmt_wp; equiv_call (_ : True)
      stmt_wp; equiv_rnd; equiv_rnd; stmt_wp; equiv_call (_ : True)
      ec_auto
    rw [e]
    have eq : Pr[ Aux(S,A).main0 () @ &m : §res ∧ ¬ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] =
        Pr[ Aux(S,A).main0 () @ &m :
          §res ∧ ((§Bowl.l).length : ℤ) ≤ MAX ∧ ¬ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] := by
      apply sub_eq_zero.mp
      apply abs_nonpos_iff.mp
      have zero : Pr[ Aux(S,A).main0 () @ &m : ¬ ((§Bowl.l).length : ℤ) ≤ MAX ] = 0 := by
        -- EC: by byphoare => //;hoare => /=;proc;inline *;call maxsize;auto => />.
        byphoare
        phoare_proc
        simp only [ENNReal.ofReal_zero]
        phoare_hoare
        hoare_call maxsize
        hoare_auto
        hoare_trivial
      rw [← zero]
      -- EC: byequiv : (!size Bowl.l <= MAX) =>//.
      byequiv_bad
      equiv_proc
      equiv_call (_ : True); equiv_rnd; equiv_call (_ : True)
      equiv_rnd; equiv_rnd; stmt_wp; equiv_call (_ : True)
      ec_auto; ec_close
    rw [eq]
    byphoare
    phoare_proc
    stmt_swap 4 3
    phoare_conseq (: _ ==> ((§Bowl.l).length : ℤ) ≤ MAX ∧ §Bowl.m1 ∈ §Bowl.l)
    case post => ec_progress; all_goals simp_all [bad]
    -- EC: seq 6 : true (1%r) (MAX%r * eps_msg) (0%r) (0%r).
    phoare_seq 6 : (True) 1 (ENNReal.ofReal ((MAX : ℝ) * eps_msg)) 0 0 True
    case invariant => exact hoareStmt_true _ _
    case first_notE => phoare_hoare; hoare_trivial
    case second_notE => phoare_hoare; hoare_auto
    case bound => intros; simp
    case second_E =>
      -- EC: by rnd; [auto => /> *; apply boundl => /# | move=> _; rewrite /eps_msg; smt(MFinT.card_gt0)].
      phoare_rnd_bound
      exact boundl _ MAX max_ge0
    all_goals try (unfold eps_msg; positivity)
  -- EC: by proc;inline*;wp;call(:true);rnd;wp;call(:true);wp;rnd;rnd;wp;call(:true);auto.
  have right : Pr[ CPA_R(S,Bowl(A)).main () @ &m : §res ∧ ¬ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] =
      Pr[ Aux(S,A).main1 () @ &m : §res ∧ ¬ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] := by
    byequiv
    equiv_proc; stmt_inline*; stmt_wp
    equiv_call (_ : True); equiv_rnd; stmt_wp; equiv_call (_ : True)
    stmt_wp; equiv_rnd; equiv_rnd; stmt_wp; equiv_call (_ : True)
    ec_auto
  rw [right]
  -- EC: have : Pr[Aux.main1() @ &m : Bowl.m0 \in Bowl.l] <= MAX%r * eps_msg; last by smt().
  have H1 : Pr[ Aux(S,A).main1 () @ &m : §Bowl.m0 ∈ §Bowl.l ] ≤ (MAX : ℝ) * eps_msg := by
    have eq : Pr[ Aux(S,A).main1 () @ &m : §Bowl.m0 ∈ §Bowl.l ] =
        Pr[ Aux(S,A).main1 () @ &m :
          ((§Bowl.l).length : ℤ) ≤ MAX ∧ §Bowl.m0 ∈ §Bowl.l ] := by
      apply sub_eq_zero.mp
      apply abs_nonpos_iff.mp
      have zero : Pr[ Aux(S,A).main1 () @ &m : ¬ ((§Bowl.l).length : ℤ) ≤ MAX ] = 0 := by
        -- EC: by byphoare => //;hoare => /=;proc;inline *;call maxsize;auto => />.
        byphoare
        phoare_proc
        simp only [ENNReal.ofReal_zero]
        phoare_hoare
        hoare_call maxsize
        hoare_auto
        hoare_trivial
      rw [← zero]
      -- EC: byequiv : (!size Bowl.l <= MAX) =>//.
      byequiv_bad
      equiv_proc
      equiv_call (_ : True); equiv_rnd; equiv_call (_ : True)
      equiv_rnd; equiv_rnd; stmt_wp; equiv_call (_ : True)
      ec_auto; ec_close
    rw [eq]
    byphoare
    phoare_proc
    stmt_swap 3 4
    -- EC: seq 6 : true (1%r) (MAX%r * eps_msg) (0%r) (0%r).
    phoare_seq 6 : (True) 1 (ENNReal.ofReal ((MAX : ℝ) * eps_msg)) 0 0 True
    case invariant => exact hoareStmt_true _ _
    case first_notE => phoare_hoare; hoare_trivial
    case second_notE => phoare_hoare; hoare_auto
    case bound => intros; simp
    case second_E =>
      -- EC: by rnd; [auto => /> *; apply boundl => /# | move=> _; rewrite /eps_msg; smt(MFinT.card_gt0)].
      phoare_rnd_bound
      exact boundl _ MAX max_ge0
    all_goals try (unfold eps_msg; positivity)
  -- EC: last by smt().
  rw [add_sub_add_left_eq_sub]
  have h := (abs_le.mp H).2
  linarith only [h, H0, H1, neg_le_abs
    (Pr[ CPA_L(S,Bowl(A)).main () @ &m : §res ∧ ¬ bad §Bowl.l §Bowl.m0 §Bowl.m1 ] -
     Pr[ Aux(S,A).main1 () @ &m : §res ∧ ¬ bad §Bowl.l §Bowl.m0 §Bowl.m1 ])]

end
end OWvsIND
end MLKEM.Security.Specification.PKE
