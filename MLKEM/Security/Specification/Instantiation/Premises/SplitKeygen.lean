import MLKEM.Security.Specification.Instantiation.Generators.MLWETrials

/-! MLKEMSecurity.ec, B_HS_KG, B_PRF_KG and B_PRF_ENC.
Keep the generic MLWE distinguishers and the conversion to the ring
explicit, then compare the individual probabilities with Generators.lean. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa.Split
open GaudisCrypt GaudisCrypt.EC Security.Specification Security.Specification.Rq Models.Gaudi
open scoped Classical Matrix

variable [p : Models.Gaudi.Params] [Keccak]

abbrev KGTest := FLPRG.Distinguisher (output := Seed × V × V)
abbrev EncTest := FLPRG.Distinguisher (output := V × V × AlgR)

module B_HS_KG using (A : KGTest) : HS.Distinguisher {
  proc distinguish (x : Reply) : Bool {
    var s : PolyVec, e : PolyVec, b : Bool;
    Noise.PRF.k <- ($x).2;
    s <- call Sampler(Noise.PRF).vec ((0 : Nat));
    e <- call Sampler(Noise.PRF).vec (kvec);
    b <- call A.distinguish (liftKG (($x).1,$s,$e));
    return $b
  };
}

variable (K : KGTest) (E : EncTest)

module B_PRF_KG using (O : NoiseOracle) : PRFGames.Test {
  proc distinguish () : Bool {
    var x : Reply, s : PolyVec, e : PolyVec, b : Bool;
    x <$ dRO;
    s <- call Sampler(O).vec ((0 : Nat));
    e <- call Sampler(O).vec (kvec);
    b <- call K.distinguish (liftKG (($x).1,$s,$e));
    return $b
  };
}

def liftEnc (x : EncOut) := (poly2alg x.1, poly2alg x.2.1, poly2polyr x.2.2)

module B_PRF_ENC using (O : NoiseOracle) : PRFGames.Test {
  proc distinguish () : Bool {
    var r : PolyVec, e1 : PolyVec, bs : Block, b : Bool;
    r <- call Sampler(O).vec ((0 : Nat));
    e1 <- call Sampler(O).vec (kvec);
    bs <- call O.f ((2*kvec).toUInt8);
    b <- call E.distinguish (liftEnc ($r,$e1,samplePolyCBD 2 $bs));
    return $b
  };
}

noncomputable abbrev DC_KG (slots : String) := MLWE_PKE_Hash.DC_KG slots mlwe
noncomputable abbrev DC_ENC (slots : String) := MLWE_PKE_Hash.DC_ENC slots mlwe
noncomputable abbrev D_KG (slots : String) := MLWE_PKE_Hash.D_KG slots mlwe
noncomputable abbrev D_ENC (slots : String) := MLWE_PKE_Hash.D_ENC slots mlwe

theorem prf_vec :
    equiv[ Sampler(Noise.PRF).vec ~ Sampler(Noise.PRF).vec :
      ={arg, Noise.PRF.k} ==> ={res, Noise.PRF.k} ] := by
  equiv_proc; sim

theorem rf_vec :
    equiv[ Sampler(Noise.RF).vec ~ Sampler(Noise.RF).vec :
      ={arg, Noise.RF.m} ==> ={res, Noise.RF.m} ] := by
  equiv_proc; sim

-- Move the algebraic challenger inputs back to coefficient vectors.
macro "split_normalize" : tactic => `(tactic| (
  have he : MLWE_PKE_Hash.prg_enc mlwe = fun r => liftEnc (prgEnc r) := rfl
  have hp : MLWE_PKE_Hash.pk_encode mlwe = fun v => pkEncode v.1 (alg2poly v.2) := rfl
  have hsk : MLWE_PKE_Hash.sk_encode mlwe = fun s => skEncode (alg2poly s) := rfl
  have hc : MLWE_PKE_Hash.c_encode mlwe =
      fun v => (encodeU (alg2poly v.1), encodeV (polyr2poly v.2)) := rfl
  have hmsg : MLWE_PKE_Hash.m_encode mlwe = fun m => poly2polyr (decode1 m) := rfl
  have hh : MLWE_PKE_Hash.H mlwe = fun a => poly2almat (matrix a) := rfl
  have hk : MLWE_PKE_Hash.pk_decode mlwe =
      fun pk => (pk.2, poly2alg (invnttv (decode12Vec pk.1))) := rfl
  have hd : MLWE_PKE_Hash.drand mlwe = srand := rfl
  simp +contextual only [hd, he, true_and, liftEnc, liftKG, decrypt_eq, hsk, hp, hc, hmsg, hh, hk, encrypt, kg,
    ← poly2almat_trmx, ← poly2alg_mmul, ← poly2alg_add, ← poly2alg_dot, ← addE, poly2algK, poly2polyrK]
  grind))

macro "split_corr" : tactic => `(tactic| (
  stmt_inline{1} 3; stmt_inline{2} 3
  stmt_inline{1} 3; stmt_inline{1} 3; stmt_inline{1} 4; stmt_inline{1} 4
  stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd; stmt_wp))

macro "split_cpa" : tactic => `(tactic| (
  stmt_inline{1} 3; stmt_inline{2} 3
  stmt_inline{1} 3; stmt_inline{1} 3; stmt_inline{1} 4
  stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd; equiv_call (_ : True)
  stmt_wp; equiv_rnd; stmt_wp))

section
variable (slots : String) (A : Corr) [Module.Declared A (coinState slots)] [Module.Declared A noiseState]

theorem hs_corr_real (mem : VariableAssignment) :
    Pr[ HS.IND(HS.PRGr,B_HS_KG(DC_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ HS.IND(HS.PRGr,Formosa.B_HS_KG(DC(A))).main () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 1; stmt_inline{2} 1
  split_corr
  equiv_call prf_vec; equiv_call prf_vec
  ec_globs; stmt_inline*; equiv_auto; ec_prep
  split_normalize

theorem hs_corr_ideal (mem : VariableAssignment) :
    Pr[ HS.IND(HS.PRGi,B_HS_KG(DC_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ HS.IND(HS.PRGi,Formosa.B_HS_KG(DC(A))).main () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 1; stmt_inline{2} 1
  split_corr
  equiv_call prf_vec; equiv_call prf_vec
  ec_globs; stmt_inline*; equiv_auto; ec_prep
  split_normalize

theorem kg_corr_real (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.PRF,(B_PRF_KG DC_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.PRF,(Formosa.B_PRF_KG DC(A))).main () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 1; stmt_inline{2} 1
  split_corr
  equiv_call prf_vec; equiv_call prf_vec
  ec_globs; stmt_inline*; equiv_auto; ec_prep
  split_normalize

theorem kg_corr_ideal (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.RF,(B_PRF_KG DC_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.RF,(Formosa.B_PRF_KG DC(A))).main () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 1; stmt_inline{2} 1
  split_corr
  equiv_call rf_vec; equiv_call rf_vec
  ec_globs; stmt_inline*; equiv_auto; ec_prep
  split_normalize

end

section
variable (slots : String) (A : CPA) [Module.Declared A (coinState slots)] [Module.Declared A noiseState]

theorem hs_cpa_real (mem : VariableAssignment) :
    Pr[ HS.IND(HS.PRGr,B_HS_KG(D_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ HS.IND(HS.PRGr,Formosa.B_HS_KG(D(A))).main () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 1; stmt_inline{2} 1
  split_cpa
  equiv_call prf_vec; equiv_call prf_vec
  ec_globs; stmt_inline*; equiv_auto; ec_prep
  split_normalize

theorem hs_cpa_ideal (mem : VariableAssignment) :
    Pr[ HS.IND(HS.PRGi,B_HS_KG(D_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ HS.IND(HS.PRGi,Formosa.B_HS_KG(D(A))).main () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 1; stmt_inline{2} 1
  split_cpa
  equiv_call prf_vec; equiv_call prf_vec
  ec_globs; stmt_inline*; equiv_auto; ec_prep
  split_normalize

theorem kg_cpa_real (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.PRF,(B_PRF_KG D_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.PRF,(Formosa.B_PRF_KG D(A))).main () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 1; stmt_inline{2} 1
  split_cpa
  equiv_call prf_vec; equiv_call prf_vec
  ec_globs; stmt_inline*; equiv_auto; ec_prep
  split_normalize

theorem kg_cpa_ideal (mem : VariableAssignment) :
    Pr[ PRFGames.IND(Noise.RF,(B_PRF_KG D_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.RF,(Formosa.B_PRF_KG D(A))).main () @ &mem : §res ] := by
  byequiv; equiv_proc
  stmt_inline{1} 1; stmt_inline{2} 1
  split_cpa
  equiv_call rf_vec; equiv_call rf_vec
  ec_globs; stmt_inline*; equiv_auto; ec_prep
  split_normalize

end

end MLKEM.Security.Specification.Formosa.Split
