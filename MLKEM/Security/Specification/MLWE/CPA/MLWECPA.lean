import MLKEM.Security.Specification.MLWE.CPA.MLWECPAGenerators
import MLKEM.Security.Specification.MLWE.CPA.MLWEFinalGame

/-! MLWE_PKE_Hash.ec, main_theorem. -/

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

theorem main_theorem (mem : VariableAssignment)
    (Ag : islossless A.guess) (Ac : islossless A.choose) :
    |Pr[ PKE.CPA(MLWE_PKE_HASH,A).main () @ &mem : §res ] - 1/2| ≤
    |Pr[ L.MLWE_H(B1(A)).main (false,false) @ &mem : §res ] -
      Pr[ L.MLWE_H(B1(A)).main (false,true) @ &mem : §res ]| +
    |Pr[ L.MLWE_H(B2(A)).main (true,false) @ &mem : §res ] -
      Pr[ L.MLWE_H(B2(A)).main (true,true) @ &mem : §res ]| +
    |Pr[ PRG_KG.IND(PRG_KG.PRGr,D_KG(A)).main () @ &mem : §res ] -
      Pr[ PRG_KG.IND(PRG_KG.PRGi,D_KG(A)).main () @ &mem : §res ]| +
    |Pr[ PRG_ENC.IND(PRG_ENC.PRGr,D_ENC(A)).main () @ &mem : §res ] -
      Pr[ PRG_ENC.IND(PRG_ENC.PRGi,D_ENC(A)).main () @ &mem : §res ]| := by
  -- EC: have := (cpa_proc A &m). rewrite (hop1_left A &m).
  have h := cpa_proc mem
  rw [hop1_left] at h
  -- EC: rewrite (hop1_right A &m). rewrite (hop2_left A &m). rewrite (hop2_right A &m).
  -- EC: rewrite (game2_equiv &m). rewrite (game2_prob &m _ _) //. by smt().
  rw [hop1_right, hop2_left, hop2_right, game2_equiv, game2_prob mem Ag Ac]
  refine le_trans (le_of_eq ?_) (abs_add_le _ _ |>.trans
    (add_le_add_left ((abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)) _))
  congr 1
  linarith only [h]

end MLKEM.Security.Specification.MLWE_PKE_Hash
