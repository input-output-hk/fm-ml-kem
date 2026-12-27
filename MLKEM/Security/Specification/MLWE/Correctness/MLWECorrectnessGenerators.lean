import MLKEM.Security.Specification.MLWE.MLWEGenerators

/-! MLWE_PKE_Hash.ec, corr_proc. First pair the last two independent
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

declare module A <: CORR_ADV {-Coins.kg, -Coins.enc}

theorem corr_real (mem : VariableAssignment) :
    Pr[ PKE.Correctness_Adv(MLWE_PKE_HASH,A).main () @ &mem : §res ] =
    Pr[ PRG_KG.IND(PRG_KG.PRGr,DC_KG(A)).main () @ &mem : §res ] := by
  -- EC: byequiv => //. proc;inline *. swap {1} 7 -5.
  byequiv; equiv_proc; stmt_inline*
  stmt_swap{1} 6 -4
  stmt_wp; equiv_call (_ : True)
  equiv_auto; ec_prep; grind [kg, enc, dec]

theorem corr_ideal (mem : VariableAssignment) :
    Pr[ PKE.Correctness_Adv(Paired,A).main () @ &mem : §res ] =
    Pr[ PRG_ENC.IND(PRG_ENC.PRGi,DC_ENC(A)).main () @ &mem : §res ] := by
  -- EC: proc;inline *. swap {1} [10..12] -6. swap {2} 3 -1.
  byequiv; equiv_proc; stmt_inline*
  stmt_swap{1} [8..9] -5; stmt_swap{2} 6 -3
  stmt_wp; equiv_call (_ : True)
  stmt_wp; equiv_rnd_dprod; stmt_wp; equiv_rnd_dprod; stmt_wp; equiv_rnd{2}
  equiv_auto; ec_prep
  have hd := (is_lossless_iff_expected _).mp drand_ll
  grind

theorem corr_middle (mem : VariableAssignment) :
    Pr[ PRG_KG.IND(PRG_KG.PRGi,DC_KG(A)).main () @ &mem : §res ] =
    Pr[ PRG_ENC.IND(PRG_ENC.PRGr,DC_ENC(A)).main () @ &mem : §res ] := by
  -- EC: by byequiv => //;proc;inline *;swap {2} 6 -5;sim;wp;rnd;wp;rnd;wp;rnd{1};auto => />.
  byequiv; equiv_proc; stmt_inline*
  stmt_swap{2} 6 -5
  stmt_wp; equiv_call (_ : True)
  stmt_wp; equiv_rnd; stmt_wp; equiv_rnd; stmt_wp; equiv_rnd{1}
  equiv_auto; ec_prep
  have hd := (is_lossless_iff_expected _).mp drand_ll
  grind

theorem corr_pair (mem : VariableAssignment) :
    Pr[ PKE.Correctness_Adv(MLWE_PKE_HASH_PROC,A).main () @ &mem : §res ] =
    Pr[ PKE.Correctness_Adv(Paired,A).main () @ &mem : §res ] := by
  byequiv; equiv_proc; stmt_inline*
  stmt_wp; equiv_rnd_dprod; equiv_rnd
  stmt_wp; equiv_call (_ : True)
  stmt_wp; equiv_rnd_dprod; equiv_auto; ec_prep; grind [dec]

-- EC: last by ring.
theorem corr_proc (mem : VariableAssignment) :
    Pr[ PKE.Correctness_Adv(MLWE_PKE_HASH,A).main () @ &mem : §res ] -
      Pr[ PKE.Correctness_Adv(MLWE_PKE_HASH_PROC,A).main () @ &mem : §res ] =
    Pr[ PRG_KG.IND(PRG_KG.PRGr,DC_KG(A)).main () @ &mem : §res ] -
      Pr[ PRG_KG.IND(PRG_KG.PRGi,DC_KG(A)).main () @ &mem : §res ] +
    Pr[ PRG_ENC.IND(PRG_ENC.PRGr,DC_ENC(A)).main () @ &mem : §res ] -
      Pr[ PRG_ENC.IND(PRG_ENC.PRGi,DC_ENC(A)).main () @ &mem : §res ] := by
  rw [corr_real, corr_pair, corr_ideal, corr_middle]
  ring

end MLKEM.Security.Specification.MLWE_PKE_Hash
