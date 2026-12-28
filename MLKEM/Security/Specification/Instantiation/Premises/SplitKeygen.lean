import GaudisCrypt.Logic.ECGoals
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
theorem mlwe_prg_enc : MLWE_PKE_Hash.prg_enc mlwe = fun r => liftEnc (prgEnc r) := rfl

theorem mlwe_pk_encode : MLWE_PKE_Hash.pk_encode mlwe = fun v => pkEncode v.1 (alg2poly v.2) := rfl

theorem mlwe_sk_encode : MLWE_PKE_Hash.sk_encode mlwe = fun s => skEncode (alg2poly s) := rfl

theorem mlwe_c_encode : MLWE_PKE_Hash.c_encode mlwe =
    fun v => (encodeU (alg2poly v.1), encodeV (polyr2poly v.2)) := rfl

theorem mlwe_m_encode : MLWE_PKE_Hash.m_encode mlwe = fun m => poly2polyr (decode1 m) := rfl

theorem mlwe_H : MLWE_PKE_Hash.H mlwe = fun a => poly2almat (matrix a) := rfl

theorem mlwe_pk_decode : MLWE_PKE_Hash.pk_decode mlwe =
    fun pk => (pk.2, poly2alg (invnttv (decode12Vec pk.1))) := rfl

theorem mlwe_drand : MLWE_PKE_Hash.drand mlwe = srand := rfl

attribute [mlkem_trial] mlwe_drand mlwe_prg_enc true_and liftEnc liftKG decrypt_eq
  mlwe_sk_encode mlwe_pk_encode mlwe_c_encode mlwe_m_encode mlwe_H mlwe_pk_decode
  encrypt kg poly2algK poly2polyrK
attribute [mlkem_trial ←] poly2almat_trmx poly2alg_mmul poly2alg_add poly2alg_dot addE

section
variable (slots : String) (A : Corr) [Module.Declared A (coinState slots)] [Module.Declared A noiseState]

set_option maxHeartbeats 1600000 in
theorem keygen_corr (mem : VariableAssignment) :
    Pr[ HS.IND(HS.PRGr,B_HS_KG(DC_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ HS.IND(HS.PRGr,Formosa.B_HS_KG(DC(A))).main () @ &mem : §res ] ∧
    Pr[ HS.IND(HS.PRGi,B_HS_KG(DC_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ HS.IND(HS.PRGi,Formosa.B_HS_KG(DC(A))).main () @ &mem : §res ] ∧
    Pr[ PRFGames.IND(Noise.PRF,(B_PRF_KG DC_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.PRF,(Formosa.B_PRF_KG DC(A))).main () @ &mem : §res ] ∧
    Pr[ PRFGames.IND(Noise.RF,(B_PRF_KG DC_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.RF,(Formosa.B_PRF_KG DC(A))).main () @ &mem : §res ] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    byequiv; equiv_proc
    stmt_inline{1} 1; stmt_inline{2} 1
    stmt_inline{1} 3; stmt_inline{2} 3
    stmt_inline{1} 3; stmt_inline{1} 3; stmt_inline{1} 4; stmt_inline{1} 4
    stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd; stmt_wp
  -- Only the ideal PRF experiment uses the random function.
  on_goals 1, 2, 3 => equiv_call prf_vec; equiv_call prf_vec
  on_goals 4 => equiv_call rf_vec; equiv_call rf_vec
  all_goals
    ec_globs; stmt_inline*; equiv_auto; ec_prep
    simp +contextual only [mlkem_trial]
    grind

end

section
variable (slots : String) (A : CPA) [Module.Declared A (coinState slots)] [Module.Declared A noiseState]

set_option maxHeartbeats 1600000 in
theorem keygen_cpa (mem : VariableAssignment) :
    Pr[ HS.IND(HS.PRGr,B_HS_KG(D_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ HS.IND(HS.PRGr,Formosa.B_HS_KG(D(A))).main () @ &mem : §res ] ∧
    Pr[ HS.IND(HS.PRGi,B_HS_KG(D_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ HS.IND(HS.PRGi,Formosa.B_HS_KG(D(A))).main () @ &mem : §res ] ∧
    Pr[ PRFGames.IND(Noise.PRF,(B_PRF_KG D_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.PRF,(Formosa.B_PRF_KG D(A))).main () @ &mem : §res ] ∧
    Pr[ PRFGames.IND(Noise.RF,(B_PRF_KG D_KG(slots,A))).main () @ &mem : §res ] =
    Pr[ PRFGames.IND(Noise.RF,(Formosa.B_PRF_KG D(A))).main () @ &mem : §res ] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    byequiv; equiv_proc
    stmt_inline{1} 1; stmt_inline{2} 1
    stmt_inline{1} 3; stmt_inline{2} 3
    stmt_inline{1} 3; stmt_inline{1} 3; stmt_inline{1} 4
    stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd; equiv_call (_ : True)
    stmt_wp; equiv_rnd; stmt_wp
  -- Only the ideal PRF experiment uses the random function.
  on_goals 1, 2, 3 => equiv_call prf_vec; equiv_call prf_vec
  on_goals 4 => equiv_call rf_vec; equiv_call rf_vec
  all_goals
    ec_globs; stmt_inline*; equiv_auto; ec_prep
    simp +contextual only [mlkem_trial]
    grind

end

end MLKEM.Security.Specification.Formosa.Split
