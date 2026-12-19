import MLKEM.Security.Specification.MLKEMSecurity
import MLKEM.Security.Specification.Instantiation.Premises.SplitEncryption

/-! MLKEMSecurity.ec, mlkem_spec_correctness_pre and mlkem_spec_correctness.
Correctness uses a zero query budget for the inner correctness reduction. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi
open scoped Classical

variable [p : Models.Gaudi.Params] [Keccak]

noncomputable def corrParams := { parameters 0 with qHC := 0, ge0_qHC := le_rfl }

noncomputable abbrev corrAdv := FO_UU.CorrReduction "MLKEM.FO" corrParams

noncomputable def correctnessFailure (impl : Operations) (mem : VariableAssignment) : ℝ :=
  Pr[ Games.Model.Correctness(Games.RO.RO.asRO,(Games.Scheme impl)).main () @ &mem : §res ]

theorem transform_corr :
    MLWE_PKE_Hash.transform mlwe corrParams = corrParams := by
  have hk : MLWE_PKE_Hash.kg mlwe = fun d => kg (prgKG d) := funext kg_eq
  have he : MLWE_PKE_Hash.enc mlwe = fun r pk m => encrypt pk m (prgEnc r) :=
    funext fun r => funext fun pk => funext fun m => encrypt_eq pk m r
  have hd : MLWE_PKE_Hash.dec mlwe = fun sk ct => some (decrypt sk ct) :=
    funext fun sk => funext (decrypt_eq sk)
  simp only [MLWE_PKE_Hash.transform, hk, he, hd]
  rfl

-- The generic game uses classical equality on the oracle key.
private def corrGet := @FMap.get Query Reply inferInstance
private def corrSet := @FMap.set Query Reply inferInstance

theorem correctness_eq (t : MatrixTotal) (mem : VariableAssignment) :
    correctnessFailure source mem =
    Pr[ (FO_UU.KGame "MLKEM.FO" corrParams hPk) () @ &mem : §res ] := by
  unfold correctnessFailure FO_UU.KGame
  byequiv; equiv_proc; stmt_inline*
  stmt_rcondt{1} 8
  · intro σ; hoare_auto
    all_goals intros; exact (keygen_eq t _ _).2.1
  stmt_rcondt{1} 16
  · intro σ; hoare_auto
    all_goals intros; exact (keygen_eq t _ _).2.2
  stmt_wp; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp
  equiv_rnd; stmt_wp; equiv_rnd; equiv_rnd (fun d => kg (prgKG d))
  ec_auto; ec_prep
  refine ⟨rfl, fun d => ⟨rfl, fun z => ⟨rfl, fun m => ⟨rfl, fun x _ => ⟨rfl, fun y _ => ?_⟩⟩⟩⟩⟩
  have eq : ∀ pk msg, source.encQuery pk msg = (msg, hPk pk) := by intros; rfl
  have dq : ∀ sk c, source.decQuery sk c = (decrypt sk.1 c, sk.2.2.1) :=
    by intros; simp [source, dec_sampler_dec]
  have dec : FO_UU.dec corrParams = fun sk c => some (decrypt sk c) := rfl
  have enc : FO_UU.enc corrParams = fun r pk m => encrypt pk m (prgEnc r) := rfl
  have rej : FO_UU.F corrParams = rejectKey := rfl
  have getE {d : DecidableEq Query} : @FMap.get Query Reply d = corrGet :=
    congrArg (@FMap.get Query Reply) (Subsingleton.elim _ _)
  have setE {d : DecidableEq Query} : @FMap.set Query Reply d = corrSet :=
    congrArg (@FMap.set Query Reply) (Subsingleton.elim _ _)
  simp only [eq, dq, dec, enc, rej, (keygen_eq t d z).1, enc_eq t, dec_eq t,
    oget, Option.getD_some, ne_eq, not_false_eq_true, reduceCtorEq, true_and,
    FMap.mem_empty, if_true, getE, setE]
  split_ifs <;> rfl

private theorem corr_noise : Module.Declared corrAdv noiseState :=
  ⟨by fp_finite, (FO_UU.fvP_CorrReduction "MLKEM.FO" corrParams).trans (by unfold noiseState; fp_disjoint)⟩

private theorem corr_declared : Module.Declared corrAdv (coinState "MLKEM.FO") :=
  ⟨by fp_finite, (FO_UU.fvP_CorrReduction "MLKEM.FO" corrParams).trans (by unfold coinState; fp_disjoint)⟩

theorem mlkem_spec_correctness_pre (t : MatrixTotal) (mem : VariableAssignment)
    (f k e : ℝ) (cb : failure mem ≤ f)
    (bounds : MLWE_PKE_Hash.CorrHybrids "MLKEM.FO" mlwe corrAdv mem k e) :
    correctnessFailure source mem ≤ f + k + e := by
  rw [failure_eq] at cb
  have hc : 1 < (Fintype.card Seed : ℤ) := by rw [card_seed]; norm_num
  have h := MLWE_PKE_Hash.correctness "MLKEM.FO" mlwe corrParams noiseParams hPk mem
    encode_noise good_decode noise_commutes cv_bound_valid f cb rfl hc
  unfold MLWE_PKE_Hash.KGame MLWE_PKE_Hash.CorrAdv at h
  rw [transform_corr] at h
  rw [correctness_eq t]
  exact h.trans (add_le_add (add_le_add le_rfl bounds.1) bounds.2)

/-- The three EasyCrypt generator inequalities for B_UC. -/
def correctnessPremises (mem : VariableAssignment) (hs prf : ℝ) : Prop :=
  Split.bounds (Split.DC_KG(("MLKEM.FO"),corrAdv)) (Split.DC_ENC(("MLKEM.FO"),corrAdv)) mem hs prf

attribute [local instance] corr_noise corr_declared

theorem mlkem_spec_correctness (h : EtaVals) (t : MatrixTotal) (mem : VariableAssignment)
    (f hs prf : ℝ) (cb : failure mem ≤ f)
    (bounds : correctnessPremises mem hs prf) :
    correctnessFailure source mem ≤ f + hs + 2 * prf := by
  have b := corr_hybrids "MLKEM.FO" corrAdv h mem hs prf
    ((Split.corr_iff "MLKEM.FO" corrAdv mem hs prf).mp bounds)
  exact (mlkem_spec_correctness_pre t mem f (hs+prf) prf cb b).trans (le_of_eq (by ring))

end MLKEM.Security.Specification.Formosa
