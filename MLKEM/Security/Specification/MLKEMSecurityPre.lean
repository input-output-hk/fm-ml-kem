import MLKEM.Security.Specification.Instantiation.MLWEChallengeGames

/-! MLKEMSecurity.ec, MLKEM_Op and FO_K with the same product oracle. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi
open scoped Classical

variable [p : Models.Gaudi.Params] [Keccak]

noncomputable abbrev fsk := @FO_UU.KEMROM.CCA.sk PublicKey PKVec _ _ Seed _ "MLKEM.FO"
noncomputable abbrev fstar := @FO_UU.KEMROM.CCA.cstar Ciphertext _ "MLKEM.FO"
noncomputable abbrev fm := @FO_UU.RO.RO.m Seed Seed _ _ _ _ Seed _ "MLKEM.FO" Seed _

def expand (sk : (PublicKey × PKVec) × Seed) : SecretKey :=
  (sk.1.2, sk.1.1, hPk sk.1.1, sk.2)

-- The generic pkhash type uses classical equality. The source compares
-- the bytes directly. Both implementations of decidable equality agree.
private def lookup := @FMap.get Query Reply inferInstance
private def update := @FMap.set Query Reply inferInstance

omit p [Keccak] in
private theorem getE {d : DecidableEq Query} : @FMap.get Query Reply d = lookup :=
  congrArg (@FMap.get Query Reply) (Subsingleton.elim _ _)
omit p [Keccak] in
private theorem setE {d : DecidableEq Query} : @FMap.set Query Reply d = update :=
  congrArg (@FMap.set Query Reply) (Subsingleton.elim _ _)

section
variable (A : Games.Adversary)
  [Module.Declared A (fsk.footprint ⊔ fstar.footprint ⊔ fm.footprint ⊔
    Games.Model.CCA.sk.footprint ⊔ Games.Model.CCA.cstar.footprint ⊔ Games.RO.RO.m.footprint)]

theorem cca_eq (t : MatrixTotal) (qHK : ℕ) (mem : VariableAssignment) :
    Games.advantage source A mem = FO_UU.ccaAdvantage "MLKEM.FO" (parameters qHK) hPk A mem := by
  unfold Games.advantage Games.win FO_UU.ccaAdvantage
  apply congrArg (fun x : ℝ => |x - 1/2|)
  byequiv
  equiv_proc
  equiv_call (_ : §Games.RO.RO.m{1} = §fm{2} ∧
    §Games.Model.CCA.cstar{1} = §fstar{2} ∧ §Games.Model.CCA.sk{1} = expand §fsk{2})
  · equiv_proc; stmt_sp; stmt_if
    · ec_auto
    · stmt_inline*; stmt_sp; stmt_rcondt{1} 1
      · ec_auto; ec_prep; simp [source, expand, checkDk]
      · ec_auto; ec_prep
        refine ⟨rfl, ?_⟩
        intro a _
        have dq : ∀ sk c, source.decQuery (expand sk) c = (decrypt sk.1.2 c, hPk sk.1.1) :=
          by intros; simp [source, expand, dec_sampler_dec]
        have d : FO_UU.dec (parameters qHK) = fun sk c => some (decrypt sk c) := rfl
        have e : FO_UU.enc (parameters qHK) = fun r pk m => encrypt pk m (prgEnc r) := rfl
        have f : FO_UU.F (parameters qHK) = rejectKey := rfl
        simp only [dq]
        simp only [d, e, f, oget, Option.getD_some, ne_eq, not_false_eq_true,
          reduceCtorEq, true_and, expand, dec_eq t, getE, setE]
        refine ⟨?_, trivial⟩
        split_ifs <;> rfl
    · ec_auto
  · equiv_proc; ec_auto; ec_prep
    constructor
    · rfl
    · intros; grind
  · stmt_inline*; stmt_rcondt{1} 11
    · intro σ; hoare_auto
      intros
      exact (keygen_eq t _ _).2.1
    · stmt_wp; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp; equiv_rnd; equiv_rnd; stmt_wp
      equiv_rnd; equiv_rnd (fun d => kg (prgKG d)); ec_auto; ec_prep
      refine ⟨rfl, fun d => ⟨rfl, fun z => ⟨rfl, fun k b _ => ⟨rfl, fun m => ⟨rfl, fun kr _ => ?_⟩⟩⟩⟩⟩
      have eq : source.encQuery = fun pk m => (m, hPk pk) := rfl
      have e : FO_UU.enc (parameters qHK) = fun r pk m => encrypt pk m (prgEnc r) := rfl
      simp only [eq, e, (keygen_eq t d z).1, enc_eq t, FMap.mem_empty, not_false_eq_true,
        if_true, expand, getE, setE]
      simp (disch := fp_disjoint) only [touched_set_of_le_compl]
      simp only [true_and]
      rintro _ _ _ _ ⟨rfl, _⟩
      rfl

end

/-- MLKEMSecurity.ec, mlkem_spec_security_pre, with the key generation
and encryption terms specialized to hs + prf and prf respectively. -/
theorem mlkem_spec_security_pre (slots : String) (t : MatrixTotal) (qHK : ℕ)
    (small : 2 * (qHK : ℤ) + 2 < (2 : ℤ)^256 - 1)
    (mem : VariableAssignment) (f hs prf : ℝ) (cb : failure mem ≤ f) :
    FO_UU.Applies "MLKEM.FO" (parameters qHK) hPk qHK fun adv RA B =>
      Private RA → Separated slots RA →
      MLWE_PKE_Hash.Hybrids slots mlwe B mem (hs + prf) prf →
      Games.advantage source adv mem ≤ bound qHK B mem f hs prf := by
  intro adv RA hA hg hr hu ht count ll priv sep hyb
  unfold Private at priv
  have hr' := hg.le.trans hr.restr
  have hp := hg.le.trans priv.restr
  letI : Module.Declared adv (fsk.footprint ⊔ fstar.footprint ⊔ fm.footprint ⊔
      Games.Model.CCA.sk.footprint ⊔ Games.Model.CCA.cstar.footprint ⊔ Games.RO.RO.m.footprint) :=
    ⟨by fp_finite, by
      rw [Footprint.le_compl_comm]
      repeat' apply sup_le
      all_goals rw [Footprint.le_compl_comm]; fp_disjoint⟩
  rw [cca_eq adv t qHK mem]
  exact fo_cca slots qHK small mem f hs prf cb adv RA count ll sep hyb

end MLKEM.Security.Specification.Formosa
