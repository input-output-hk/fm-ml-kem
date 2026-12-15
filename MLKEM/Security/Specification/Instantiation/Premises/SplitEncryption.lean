import MLKEM.Security.Specification.Instantiation.Premises.SplitKeygen

/-! MLKEMSecurity.ec, B_PRF_ENC. Pair the three independent samples
to match D_ENC and DC_ENC, then transport them with kg_law. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa.Split
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi
open scoped Classical Matrix

variable [p : Models.Gaudi.Params] [Keccak]

section
variable (T : Trial)

module Pair using (O : NoiseOracle) : PRFGames.Test {
  proc distinguish () : Bool {
    var r : PolyVec, e1 : PolyVec, bs : Block, rho : Seed, se : PolyVec × PolyVec, b : Bool;
    r <- call Sampler(O).vec ((0 : Nat));
    e1 <- call Sampler(O).vec (kvec);
    bs <- call O.f ((2*kvec).toUInt8);
    rho <$ srand;
    se <$ dprod shortVec shortVec;
    b <- call T.test (($rho,$se), ($r,$e1,samplePolyCBD 2 $bs));
    return $b
  };
}

module PackedEnc using (O : NoiseOracle) : PRFGames.Test {
  proc distinguish () : Bool {
    var r : PolyVec, e1 : PolyVec, bs : Block, kgout : KGOut, b : Bool;
    r <- call Sampler(O).vec ((0 : Nat));
    e1 <- call Sampler(O).vec (kvec);
    bs <- call O.f ((2*kvec).toUInt8);
    kgout <$ dprod srand (dprod shortVec shortVec);
    b <- call T.test ($kgout, ($r,$e1,samplePolyCBD 2 $bs));
    return $b
  };
}

end

section
declare module T <: Trial {-Noise.RF.m,-Noise.PRF.k}

theorem packing_real (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.PRF,(PackedEnc T)).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.PRF,(Formosa.B_PRF_ENC T)).main () @ &mem : §res ] := by
  trans Pr[ PRFGames.IND(Noise.PRF,(Pair T)).main () @ &mem : §res ]
  all_goals
    byequiv; equiv_proc
    stmt_inline{1} 1; stmt_inline{2} 1
    stmt_wp; equiv_call (_ : True); equiv_rnd_dprod
    try (equiv_rnd)
    stmt_inline{1} 3; stmt_inline{2} 3; stmt_wp
    equiv_call prf_vec; equiv_call prf_vec
    stmt_inline*; ec_auto; ec_prep; grind

theorem packing_ideal (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.RF,(PackedEnc T)).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.RF,(Formosa.B_PRF_ENC T)).main () @ &mem : §res ] := by
  trans Pr[ PRFGames.IND(Noise.RF,(Pair T)).main () @ &mem : §res ]
  all_goals
    byequiv; equiv_proc
    stmt_inline{1} 1; stmt_inline{2} 1
    stmt_wp; equiv_call (_ : True); equiv_rnd_dprod
    try (equiv_rnd)
    equiv_call (_ : ={arg, Noise.RF.m} ==> ={res, Noise.RF.m})
    · equiv_proc; sim
    equiv_call rf_vec; equiv_call rf_vec
    stmt_inline*; ec_auto; ec_prep; grind

end

section
variable (slots : String) (A : Corr) [Module.Declared A (coinState slots)] [Module.Declared A noiseState]

theorem enc_corr_real (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.PRF,(B_PRF_ENC DC_ENC(slots,A))).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.PRF,(Formosa.B_PRF_ENC DC(A))).main () @ &mem : §res ] := by
  letI : Module.Declared (DC(A)) noiseState :=
    ⟨by fp_finite, (trialDC_fp A).trans (Module.Declared.restr (A := A) (S := noiseState))⟩
  rw [← packing_real]
  symm
  byequiv; equiv_proc
  stmt_inline{1} 1; stmt_inline{2} 1
  stmt_inline{1} 4; stmt_inline{2} 4
  stmt_inline{2} 4; stmt_inline{2} 4; stmt_inline{2} 5; stmt_inline{2} 5
  stmt_wp; equiv_call (_ : True); stmt_wp
  equiv_rnd liftKG; stmt_wp
  stmt_inline{1} 3; stmt_inline{2} 3; stmt_wp
  equiv_call prf_vec; equiv_call prf_vec
  stmt_inline*; ec_auto; ec_prep
  simp only [← kg_law]
  split_normalize

theorem enc_corr_ideal (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.RF,(B_PRF_ENC DC_ENC(slots,A))).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.RF,(Formosa.B_PRF_ENC DC(A))).main () @ &mem : §res ] := by
  letI : Module.Declared (DC(A)) noiseState :=
    ⟨by fp_finite, (trialDC_fp A).trans (Module.Declared.restr (A := A) (S := noiseState))⟩
  rw [← packing_ideal]
  symm
  byequiv; equiv_proc
  stmt_inline{1} 1; stmt_inline{2} 1
  stmt_inline{1} 4; stmt_inline{2} 4
  stmt_inline{2} 4; stmt_inline{2} 4; stmt_inline{2} 5; stmt_inline{2} 5
  stmt_wp; equiv_call (_ : True); stmt_wp
  equiv_rnd liftKG; stmt_wp
  equiv_call (_ : ={arg, Noise.RF.m} ==> ={res, Noise.RF.m})
  · equiv_proc; sim
  equiv_call rf_vec; equiv_call rf_vec
  stmt_inline*; ec_auto; ec_prep
  simp only [← kg_law]
  split_normalize

end

section
variable (slots : String) (A : CPA) [Module.Declared A (coinState slots)] [Module.Declared A noiseState]

theorem enc_cpa_real (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.PRF,(B_PRF_ENC D_ENC(slots,A))).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.PRF,(Formosa.B_PRF_ENC D(A))).main () @ &mem : §res ] := by
  letI : Module.Declared (D(A)) noiseState :=
    ⟨by fp_finite, (trialD_fp A).trans (Module.Declared.restr (A := A) (S := noiseState))⟩
  rw [← packing_real]
  symm
  byequiv; equiv_proc
  stmt_inline{1} 1; stmt_inline{2} 1
  stmt_inline{1} 4; stmt_inline{2} 4
  stmt_inline{2} 4; stmt_inline{2} 4; stmt_inline{2} 5
  stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd; equiv_call (_ : True); stmt_wp
  equiv_rnd liftKG; stmt_wp
  stmt_inline{1} 3; stmt_inline{2} 3; stmt_wp
  equiv_call prf_vec; equiv_call prf_vec
  stmt_inline*; ec_auto; ec_prep
  simp only [← kg_law]
  split_normalize

theorem enc_cpa_ideal (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.RF,(B_PRF_ENC D_ENC(slots,A))).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.RF,(Formosa.B_PRF_ENC D(A))).main () @ &mem : §res ] := by
  letI : Module.Declared (D(A)) noiseState :=
    ⟨by fp_finite, (trialD_fp A).trans (Module.Declared.restr (A := A) (S := noiseState))⟩
  rw [← packing_ideal]
  symm
  byequiv; equiv_proc
  stmt_inline{1} 1; stmt_inline{2} 1
  stmt_inline{1} 4; stmt_inline{2} 4
  stmt_inline{2} 4; stmt_inline{2} 4; stmt_inline{2} 5
  stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd; equiv_call (_ : True); stmt_wp
  equiv_rnd liftKG; stmt_wp
  equiv_call (_ : ={arg, Noise.RF.m} ==> ={res, Noise.RF.m})
  · equiv_proc; sim
  equiv_call rf_vec; equiv_call rf_vec
  stmt_inline*; ec_auto; ec_prep
  simp only [← kg_law]
  split_normalize

end

-- EC: k_i (two key-generation experiments) and e_i (encryption).
def bounds (K : KGTest) (E : EncTest) (mem : VariableAssignment) (hs prf : ℝ) : Prop :=
  |Pr[ HS.IND(HS.PRGr,B_HS_KG(K)).main () @ &mem : §res ] -
    Pr[ HS.IND(HS.PRGi,B_HS_KG(K)).main () @ &mem : §res ]| ≤ hs ∧
  |Pr[ PRFGames.IND(Noise.PRF,(B_PRF_KG K)).main () @ &mem : §res ] -
    Pr[ PRFGames.IND(Noise.RF,(B_PRF_KG K)).main () @ &mem : §res ]| ≤ prf ∧
  |Pr[ PRFGames.IND(Noise.PRF,(B_PRF_ENC E)).main () @ &mem : §res ] -
    Pr[ PRFGames.IND(Noise.RF,(B_PRF_ENC E)).main () @ &mem : §res ]| ≤ prf

theorem corr_iff (slots : String) (A : Corr) [Module.Declared A (coinState slots)]
    [Module.Declared A noiseState] (mem : VariableAssignment) (hs prf : ℝ) :
    bounds (DC_KG(slots,A)) (DC_ENC(slots,A)) mem hs prf ↔
      generatorBounds (DC(A)) mem hs prf := by
  unfold bounds generatorBounds
  rw [hs_corr_real, hs_corr_ideal, kg_corr_real, kg_corr_ideal, enc_corr_real, enc_corr_ideal]

theorem cpa_iff (slots : String) (A : CPA) [Module.Declared A (coinState slots)]
    [Module.Declared A noiseState] (mem : VariableAssignment) (hs prf : ℝ) :
    bounds (D_KG(slots,A)) (D_ENC(slots,A)) mem hs prf ↔
      generatorBounds (D(A)) mem hs prf := by
  unfold bounds generatorBounds
  rw [hs_cpa_real, hs_cpa_ideal, kg_cpa_real, kg_cpa_ideal, enc_cpa_real, enc_cpa_ideal]

end MLKEM.Security.Specification.Formosa.Split
