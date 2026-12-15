import MLKEM.Security.Specification.Instantiation.Generators.MLWEPackedTrials

/-! Relate the coefficient-domain trials to MLWE_PKE_Hash. -/
set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi
open scoped Classical Matrix

variable [p : Models.Gaudi.Params] [Keccak]

noncomputable abbrev algReal := MLWE_PKE_Hash.MLWE_PKE_HASH mlwe
noncomputable abbrev algIdeal := MLWE_PKE_Hash.MLWE_PKE_HASH_PROC mlwe
noncomputable abbrev algInd := MLWE_PKE_Hash.PRG_ENC.IND mlwe
noncomputable abbrev algPrg := MLWE_PKE_Hash.PRG_ENC.PRGr mlwe
noncomputable abbrev algD (slots : String) := MLWE_PKE_Hash.D_ENC slots mlwe
noncomputable abbrev algDC (slots : String) := MLWE_PKE_Hash.DC_ENC slots mlwe

noncomputable abbrev coinState (slots : String) :=
  (@MLWE_PKE_Hash.Coins.kg kvec AlgR Seed _ _ slots).footprint ⊔
  (@MLWE_PKE_Hash.Coins.enc kvec AlgR _ slots).footprint

noncomputable abbrev noiseState := Noise.RF.m.footprint ⊔ Noise.PRF.k.footprint

section
variable (slots : String) (A : CPA) [Module.Declared A noiseState]
  [Module.Declared A (coinState slots)]

theorem trial_cpa_real (h : EtaVals) (mem : VariableAssignment) :
    Pr[ Trials(D(A)).real () @ &mem : §res ] =
    Pr[ PKE.CPA(algReal,A).main () @ &mem : §res ] := by
  byequiv; equiv_proc; stmt_inline*
  stmt_swap{2} 7 -5
  stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd; equiv_call (_ : True)
  ec_auto; ec_prep
  have hd : MLWE_PKE_Hash.drand mlwe = srand := rfl
  simp only [hd, kg_eq, encrypt_eq, prgKG, h.1]
  grind

omit [Module.Declared A noiseState] in
theorem trial_cpa_mid (mem : VariableAssignment) :
    Pr[ Packed(D(A)).mid () @ &mem : §res ] =
    Pr[ algInd(algPrg,algD(slots,A)).main () @ &mem : §res ] := by
  byequiv; equiv_proc; stmt_inline*
  stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd; equiv_call (_ : True)
  stmt_wp; equiv_rnd liftKG; ec_auto; ec_prep

  refine ⟨rfl, fun a => ⟨(kg_law).symm, ?_⟩⟩
  intro x _
  have he : MLWE_PKE_Hash.PRG_ENC.prg mlwe = fun r =>
      (poly2alg (prgEnc r).1, poly2alg (prgEnc r).2.1, poly2polyr (prgEnc r).2.2) := rfl
  have hp : MLWE_PKE_Hash.pk_encode mlwe = fun v => pkEncode v.1 (alg2poly v.2) := rfl
  have hc : MLWE_PKE_Hash.c_encode mlwe =
      fun v => (encodeU (alg2poly v.1), encodeV (polyr2poly v.2)) := rfl
  have hmsg : MLWE_PKE_Hash.m_encode mlwe = fun m => poly2polyr (decode1 m) := rfl
  have hh : MLWE_PKE_Hash.H mlwe = fun a => poly2almat (matrix a) := rfl
  have hk : MLWE_PKE_Hash.pk_decode mlwe =
      fun pk => (pk.2, poly2alg (invnttv (decode12Vec pk.1))) := rfl
  constructor
  · simp only [liftKG, kg, hp, hh, ← poly2alg_mmul, ← poly2alg_add, poly2algK]
  rintro r₁ g₁ r₂ g₂ _ hcoins ⟨rfl,hg⟩
  simp only [he] at hcoins
  simp only [hcoins, liftKG, hp, hc, hmsg, hh, hk, encrypt, kg, ← poly2almat_trmx, ← poly2alg_mmul,
    ← poly2alg_add, ← poly2alg_dot, ← addE, poly2algK, poly2polyrK]
  grind

omit [Module.Declared A noiseState] in
theorem trial_cpa_ideal (mem : VariableAssignment) :
    Pr[ Trials(D(A)).ideal () @ &mem : §res ] =
    Pr[ PKE.CPA(algIdeal,A).main () @ &mem : §res ] := by
  byequiv; equiv_proc; stmt_inline*
  stmt_swap{2} [10..12] -9
  stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd; equiv_call (_ : True)
  stmt_wp; equiv_rnd poly2alg; equiv_rnd poly2alg; equiv_rnd; stmt_wp
  equiv_rnd poly2polyr; stmt_wp; equiv_rnd poly2alg; stmt_wp; equiv_rnd poly2alg
  ec_auto; ec_prep
  have hs : MLWE_PKE_Hash.dseed mlwe = srand := rfl
  have hd : MLWE_PKE_Hash.dshort_R mlwe =
      (shortPoly >>= fun x => pure (poly2polyr x)) := rfl
  simp only [hs,hd,short_law,true_and]
  intro r _ e1 _ e2 _ rho s _ e _
  have hp : MLWE_PKE_Hash.pk_encode mlwe = fun v => pkEncode v.1 (alg2poly v.2) := rfl
  have hc : MLWE_PKE_Hash.c_encode mlwe =
      fun v => (encodeU (alg2poly v.1), encodeV (polyr2poly v.2)) := rfl
  have hmsg : MLWE_PKE_Hash.m_encode mlwe = fun m => poly2polyr (decode1 m) := rfl
  have hh : MLWE_PKE_Hash.H mlwe = fun a => poly2almat (matrix a) := rfl
  have hk : MLWE_PKE_Hash.pk_decode mlwe =
      fun pk => (pk.2, poly2alg (invnttv (decode12Vec pk.1))) := rfl
  simp only [hp, hc, hmsg, hh, hk, encrypt, kg, ← poly2almat_trmx, ← poly2alg_mmul,
    ← poly2alg_add, ← poly2alg_dot, ← addE, poly2algK, poly2polyrK]
  grind

omit [Module.Declared A noiseState] in
@[fp_bound] theorem trialD_fp : FVP.fvP (D(A)) ≤ FVP.fvP A := by fp_module

theorem cpa_hybrids (h : EtaVals) (mem : VariableAssignment) (hs prf : ℝ)
    (bounds : generatorBounds (D(A)) mem hs prf) :
    MLWE_PKE_Hash.CPAHybrids slots mlwe A mem (hs+prf) prf := by
  letI : Module.Declared (D(A)) noiseState :=
    ⟨by fp_finite, (trialD_fp A).trans (Module.Declared.restr (A := A) (S := noiseState))⟩
  have b := trial_bounds (D(A)) h mem hs prf bounds
  unfold trialBounds at b
  rw [trial_cpa_real A h, packed_mid, trial_cpa_mid slots A, trial_cpa_ideal A] at b
  unfold MLWE_PKE_Hash.CPAHybrids
  rw [← MLWE_PKE_Hash.cpa_real, MLWE_PKE_Hash.cpa_middle, ← MLWE_PKE_Hash.cpa_ideal,
    ← MLWE_PKE_Hash.cpa_pair]
  exact b

end

section
variable (slots : String) (A : Corr) [Module.Declared A noiseState]
  [Module.Declared A (coinState slots)]

theorem trial_corr_real (h : EtaVals) (mem : VariableAssignment) :
    Pr[ Trials(DC(A)).real () @ &mem : §res ] =
    Pr[ PKE.Correctness_Adv(algReal,A).main () @ &mem : §res ] := by
  byequiv; equiv_proc; stmt_inline*
  stmt_swap{2} 6 -4
  stmt_wp; equiv_call (_ : True)
  ec_auto; ec_prep
  have hd : MLWE_PKE_Hash.drand mlwe = srand := rfl
  simp only [hd, kg_eq, encrypt_eq, decrypt_eq, prgKG, h.1]
  grind

omit [Module.Declared A noiseState] in
theorem trial_corr_mid (mem : VariableAssignment) :
    Pr[ Packed(DC(A)).mid () @ &mem : §res ] =
    Pr[ algInd(algPrg,algDC(slots,A)).main () @ &mem : §res ] := by
  byequiv; equiv_proc; stmt_inline*
  stmt_wp; equiv_call (_ : True)
  stmt_wp; equiv_rnd liftKG; ec_auto; ec_prep

  refine ⟨rfl, fun a => ⟨(kg_law).symm, ?_⟩⟩
  intro x _
  have he : MLWE_PKE_Hash.PRG_ENC.prg mlwe = fun r =>
      (poly2alg (prgEnc r).1, poly2alg (prgEnc r).2.1, poly2polyr (prgEnc r).2.2) := rfl
  have hsk : MLWE_PKE_Hash.sk_encode mlwe = fun s => skEncode (alg2poly s) := rfl
  have hp : MLWE_PKE_Hash.pk_encode mlwe = fun v => pkEncode v.1 (alg2poly v.2) := rfl
  have hc : MLWE_PKE_Hash.c_encode mlwe =
      fun v => (encodeU (alg2poly v.1), encodeV (polyr2poly v.2)) := rfl
  have hmsg : MLWE_PKE_Hash.m_encode mlwe = fun m => poly2polyr (decode1 m) := rfl
  have hh : MLWE_PKE_Hash.H mlwe = fun a => poly2almat (matrix a) := rfl
  have hk : MLWE_PKE_Hash.pk_decode mlwe =
      fun pk => (pk.2, poly2alg (invnttv (decode12Vec pk.1))) := rfl
  constructor
  · simp only [liftKG, kg, hsk, hp, hh, ← poly2alg_mmul, ← poly2alg_add, poly2algK]
  rintro r₁ g₁ r₂ g₂ _ hcoins ⟨rfl,hg⟩
  simp only [he] at hcoins
  simp only [hcoins, liftKG, decrypt_eq, hsk, hp, hc, hmsg, hh, hk, encrypt, kg, ← poly2almat_trmx, ← poly2alg_mmul,
    ← poly2alg_add, ← poly2alg_dot, ← addE, poly2algK, poly2polyrK]
  grind

omit [Module.Declared A noiseState] in
theorem trial_corr_ideal (mem : VariableAssignment) :
    Pr[ Trials(DC(A)).ideal () @ &mem : §res ] =
    Pr[ PKE.Correctness_Adv(algIdeal,A).main () @ &mem : §res ] := by
  byequiv; equiv_proc; stmt_inline*
  stmt_swap{2} [9..11] -8
  stmt_wp; equiv_call (_ : True)
  stmt_wp; equiv_rnd poly2alg; equiv_rnd poly2alg; equiv_rnd; stmt_wp
  equiv_rnd poly2polyr; stmt_wp; equiv_rnd poly2alg; stmt_wp; equiv_rnd poly2alg
  ec_auto; ec_prep
  have hs : MLWE_PKE_Hash.dseed mlwe = srand := rfl
  have hd : MLWE_PKE_Hash.dshort_R mlwe =
      (shortPoly >>= fun x => pure (poly2polyr x)) := rfl
  simp only [hs,hd,short_law,true_and]
  intro r _ e1 _ e2 _ rho s _ e _
  have hsk : MLWE_PKE_Hash.sk_encode mlwe = fun s => skEncode (alg2poly s) := rfl
  have hp : MLWE_PKE_Hash.pk_encode mlwe = fun v => pkEncode v.1 (alg2poly v.2) := rfl
  have hc : MLWE_PKE_Hash.c_encode mlwe =
      fun v => (encodeU (alg2poly v.1), encodeV (polyr2poly v.2)) := rfl
  have hmsg : MLWE_PKE_Hash.m_encode mlwe = fun m => poly2polyr (decode1 m) := rfl
  have hh : MLWE_PKE_Hash.H mlwe = fun a => poly2almat (matrix a) := rfl
  have hk : MLWE_PKE_Hash.pk_decode mlwe =
      fun pk => (pk.2, poly2alg (invnttv (decode12Vec pk.1))) := rfl
  have hdec (sk : PKVec) (c : Ciphertext) :
      mlwe.m_decode ((mlwe.c_decode c).2 - mlwe.sk_decode sk ⬝ᵥ (mlwe.c_decode c).1) =
        decrypt sk c := Option.some.inj (decrypt_eq sk c)
  simp only [hdec, hsk, hp, hc, hmsg, hh, hk, encrypt, kg, ← poly2almat_trmx, ← poly2alg_mmul,
    ← poly2alg_add, ← poly2alg_dot, ← addE, poly2algK, poly2polyrK]
  grind

omit [Module.Declared A noiseState] in
@[fp_bound] theorem trialDC_fp : FVP.fvP (DC(A)) ≤ FVP.fvP A := by fp_module

theorem corr_hybrids (h : EtaVals) (mem : VariableAssignment) (hs prf : ℝ)
    (bounds : generatorBounds (DC(A)) mem hs prf) :
    MLWE_PKE_Hash.CorrHybrids slots mlwe A mem (hs+prf) prf := by
  letI : Module.Declared (DC(A)) noiseState :=
    ⟨by fp_finite, (trialDC_fp A).trans (Module.Declared.restr (A := A) (S := noiseState))⟩
  have b := trial_bounds (DC(A)) h mem hs prf bounds
  unfold trialBounds at b
  rw [trial_corr_real A h, packed_mid, trial_corr_mid slots A, trial_corr_ideal A] at b
  unfold MLWE_PKE_Hash.CorrHybrids
  rw [← MLWE_PKE_Hash.corr_real, MLWE_PKE_Hash.corr_middle, ← MLWE_PKE_Hash.corr_ideal,
    ← MLWE_PKE_Hash.corr_pair]
  exact b

end
end MLKEM.Security.Specification.Formosa
