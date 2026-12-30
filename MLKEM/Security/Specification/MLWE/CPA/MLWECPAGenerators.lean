import MLKEM.Security.Specification.MLWE.MLWEGenerators

/-! MLWE_PKE_Hash.ec, cpa_proc. First pair the last two independent
draws. Then couple each pair and its first draw to the ideal triple. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.MLWE_PKE_Hash
open GaudisCrypt GaudisCrypt.EC
open scoped Classical Matrix

variable {n : ℕ} {R seed : Type} [CommRing R] [Inhabited R] [Inhabited seed]
  {randomness pkey skey plaintext ciphertext : Type}
  [Inhabited randomness] [Inhabited pkey] [Inhabited skey]
  [Inhabited plaintext] [Inhabited ciphertext]
  (cloneName : String) (params : Params (n := n) (R := R) (seed := seed) (randomness := randomness)
    (pkey := pkey) (skey := skey) (plaintext := plaintext) (ciphertext := ciphertext))

attribute [local ec_random] L.dshort_ll L.duni_ll dseed_ll dshort_R_ll duni_R_ll drand_ll

declare module A <: Adversary {-Coins.kg, -Coins.enc}

theorem cpa_real (mem : VariableAssignment) :
    Pr[ PKE.CPA(MLWE_PKE_HASH,A).main () @ &mem : §res ] =
    Pr[ PRG_KG.IND(PRG_KG.PRGr,D_KG(A)).main () @ &mem : §res ] := by
  -- EC: byequiv => //. proc;inline *. swap {1} 8 -6.
  byequiv; equiv_proc; stmt_inline*
  stmt_swap{1} 7 -5
  stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd; equiv_call (_ : True)
  equiv_auto; ec_prep; grind [kg, enc]

theorem cpa_ideal (mem : VariableAssignment) :
    Pr[ PKE.CPA(Paired,A).main () @ &mem : §res ] =
    Pr[ PRG_ENC.IND(PRG_ENC.PRGi,D_ENC(A)).main () @ &mem : §res ] := by
  -- EC: proc;inline *. swap {1} [11..13] -7. swap {2} 3 -1.
  byequiv; equiv_proc; stmt_inline*
  stmt_swap{1} [9..10] -6; stmt_swap{2} 6 -3
  stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd; equiv_call (_ : True)
  stmt_wp; equiv_rnd_dprod; stmt_wp; equiv_rnd_dprod; stmt_wp; equiv_rnd{2}
  equiv_auto; ec_prep
  have hd := (is_lossless_iff_expected _).mp drand_ll
  grind

theorem cpa_middle (mem : VariableAssignment) :
    Pr[ PRG_KG.IND(PRG_KG.PRGi,D_KG(A)).main () @ &mem : §res ] =
    Pr[ PRG_ENC.IND(PRG_ENC.PRGr,D_ENC(A)).main () @ &mem : §res ] := by
  -- EC: by byequiv => //;proc;inline *;swap {2} 6 -5;sim;wp;rnd;wp;rnd;wp;rnd{1};auto => />.
  byequiv; equiv_proc; stmt_inline*
  stmt_swap{2} 6 -5
  stmt_wp; equiv_call (_ : True); stmt_wp; equiv_rnd; equiv_call (_ : True)
  stmt_wp; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp; equiv_rnd{1}
  equiv_auto; ec_prep
  have hd := (is_lossless_iff_expected _).mp drand_ll
  grind

theorem cpa_pair (mem : VariableAssignment) :
    Pr[ PKE.CPA(MLWE_PKE_HASH_PROC,A).main () @ &mem : §res ] =
    Pr[ PKE.CPA(Paired,A).main () @ &mem : §res ] := by
  byequiv; equiv_proc; stmt_inline*
  equiv_call (_ : True); stmt_wp; equiv_rnd_dprod; equiv_rnd
  stmt_wp; equiv_rnd; equiv_call (_ : True)
  stmt_wp; equiv_rnd_dprod; equiv_auto; ec_progress

-- EC: last by ring.
theorem cpa_proc (mem : VariableAssignment) :
    Pr[ PKE.CPA(MLWE_PKE_HASH,A).main () @ &mem : §res ] -
      Pr[ PKE.CPA(MLWE_PKE_HASH_PROC,A).main () @ &mem : §res ] =
    Pr[ PRG_KG.IND(PRG_KG.PRGr,D_KG(A)).main () @ &mem : §res ] -
      Pr[ PRG_KG.IND(PRG_KG.PRGi,D_KG(A)).main () @ &mem : §res ] +
    Pr[ PRG_ENC.IND(PRG_ENC.PRGr,D_ENC(A)).main () @ &mem : §res ] -
      Pr[ PRG_ENC.IND(PRG_ENC.PRGi,D_ENC(A)).main () @ &mem : §res ] := by
  rw [cpa_real, cpa_pair, cpa_ideal, cpa_middle]
  ring

end MLKEM.Security.Specification.MLWE_PKE_Hash
