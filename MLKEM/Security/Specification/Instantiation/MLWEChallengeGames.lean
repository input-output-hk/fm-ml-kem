import MLKEM.Security.Specification.Instantiation.MLWEProductLaws

/-! Transport the two MLWE games back from ring coordinates to the
concrete experiments of Security768.ec and Security1024.ec. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi
open scoped Classical Matrix

variable [Params] [Keccak]

noncomputable abbrev algMain := MLWE_PKE_Hash.L.MLWE_H mlwe
noncomputable abbrev algB1 := MLWE_PKE_Hash.B1 mlwe
noncomputable abbrev algB2 := MLWE_PKE_Hash.B2 mlwe

variable (A : CPA)

theorem challenge1_eq (mem : VariableAssignment) (b : Bool) :
    Pr[ MLWE_H(B1(A)).main (false,b) @ &mem : §res ] =
    Pr[ algMain(algB1(A)).main (false,b) @ &mem : §res ] := by
  byequiv; equiv_proc; stmt_inline*
  stmt_wp; equiv_call (_ : True); stmt_wp
  equiv_rnd poly2polyr; equiv_rnd poly2alg; equiv_rnd poly2alg; stmt_wp
  equiv_rnd; equiv_call (_ : True); stmt_wp
  equiv_rnd poly2polyr; stmt_wp; equiv_rnd poly2polyr
  equiv_rnd poly2alg; equiv_rnd poly2alg; stmt_wp
  equiv_rnd poly2alg; equiv_rnd poly2alg; equiv_rnd; equiv_auto; ec_prep
  have hs : MLWE_PKE_Hash.dseed mlwe = srand := rfl
  have hd : MLWE_PKE_Hash.dshort_R mlwe =
      (shortPoly >>= fun x => pure (poly2polyr x)) := rfl
  have hu : MLWE_PKE_Hash.duni_R mlwe =
      (uniformPoly >>= fun x => pure (poly2polyr x)) := rfl
  have hm : MLWE_PKE_Hash.L.H mlwe = fun a => poly2almat (matrix a) := rfl
  have hp : MLWE_PKE_Hash.pk_encode mlwe = fun v => pkEncode v.1 (alg2poly v.2) := rfl
  have hc : MLWE_PKE_Hash.c_encode mlwe =
      fun v => (encodeU (alg2poly v.1), encodeV (polyr2poly v.2)) := rfl
  have hmsg : MLWE_PKE_Hash.m_encode mlwe = fun m => poly2polyr (decode1 m) := rfl
  have hh : MLWE_PKE_Hash.H mlwe = fun a => poly2almat (matrix a) := rfl
  have hk : MLWE_PKE_Hash.pk_decode mlwe =
      fun pk => (pk.2, poly2alg (invnttv (decode12Vec pk.1))) := rfl
  rename_i he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  simp only [hs,hd,hu,short_law,uniform_law,true_and]
  intro a s _ e _ u _ t _ e' _ v _
  cases b₁ <;> cases tr₁ <;>
    simp only [if_true, Bool.false_eq_true, if_false, hm, hp, hc, hmsg, hh, hk, encrypt,
      ← poly2almat_trmx, ← poly2alg_mmul, ← poly2alg_add, ← poly2alg_dot,
      ← addE, poly2algK, poly2polyrK, true_and] <;> grind

theorem challenge2_eq (mem : VariableAssignment) (b : Bool) :
    Pr[ MLWE_H(B2(A)).main (true,b) @ &mem : §res ] =
    Pr[ algMain(algB2(A)).main (true,b) @ &mem : §res ] := by
  byequiv; equiv_proc; stmt_inline*
  stmt_wp; equiv_call (_ : True); stmt_wp
  equiv_rnd; equiv_call (_ : True); stmt_wp
  equiv_rnd poly2polyr; stmt_wp; equiv_rnd poly2polyr
  equiv_rnd poly2alg; equiv_rnd poly2alg; stmt_wp
  equiv_rnd poly2alg; equiv_rnd poly2alg; equiv_rnd; equiv_auto; ec_prep
  have hs : MLWE_PKE_Hash.dseed mlwe = srand := rfl
  have hd : MLWE_PKE_Hash.dshort_R mlwe =
      (shortPoly >>= fun x => pure (poly2polyr x)) := rfl
  have hu : MLWE_PKE_Hash.duni_R mlwe =
      (uniformPoly >>= fun x => pure (poly2polyr x)) := rfl
  have hm : MLWE_PKE_Hash.L.H mlwe = fun a => poly2almat (matrix a) := rfl
  have hp : MLWE_PKE_Hash.pk_encode mlwe = fun v => pkEncode v.1 (alg2poly v.2) := rfl
  have hc : MLWE_PKE_Hash.c_encode mlwe =
      fun v => (encodeU (alg2poly v.1), encodeV (polyr2poly v.2)) := rfl
  have hmsg : MLWE_PKE_Hash.m_encode mlwe = fun m => poly2polyr (decode1 m) := rfl
  rename_i he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  simp only [hs,hd,hu,short_law,uniform_law,true_and]
  intro a s _ e _ u _ t _ e' _ v _
  cases b₁ <;> cases tr₁ <;>
    simp only [if_true, Bool.false_eq_true, if_false, hm, hp, hc, hmsg,
      ← poly2almat_trmx, ← poly2alg_mmul, ← poly2alg_add, ← poly2alg_dot,
      ← addE, poly2algK, poly2polyrK, true_and] <;> grind

theorem mlweGaps_eq (mem : VariableAssignment) :
    mlweGaps A mem = MLWE_PKE_Hash.mlweGaps mlwe A mem := by
  rw [mlweGaps, challenge1_eq, challenge1_eq, challenge2_eq, challenge2_eq]
  rfl

/-- The FO game is now bounded using the exact failure experiment and
MLWE games of the source contract. The two generator bounds remain. -/
theorem fo_cca (slots : String) (qHK : ℕ) (small : 2 * (qHK : ℤ) + 2 < (2 : ℤ)^256 - 1)
    (mem : VariableAssignment) (f hs prf : ℝ) (cb : failure mem ≤ f) :
    FO_UU.Applies "MLKEM.FO" (parameters qHK) hPk qHK fun adv RA B =>
      Separated slots RA → MLWE_PKE_Hash.Hybrids slots mlwe B mem (hs + prf) prf →
      FO_UU.ccaAdvantage "MLKEM.FO" (parameters qHK) hPk adv mem ≤ bound qHK B mem f hs prf := by
  rw [failure_eq] at cb
  have hh := algebraic_cca slots qHK small mem f (hs + prf) prf cb
  intro adv RA hA hg hr hu ht count ll sep hyb
  have hb := hh adv RA count ll sep hyb
  refine hb.trans (le_of_eq ?_)
  rw [bound, mlweGaps_eq, mlweGaps_eq]
  ring

end MLKEM.Security.Specification.Formosa
