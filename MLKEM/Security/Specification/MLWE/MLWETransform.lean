import MLKEM.Security.Specification.MLWE.CPA.MLWECPA
import MLKEM.Security.Specification.MLWE.Correctness.MLWECorrectness
import MLKEM.Security.Specification.FO_MLKEM.TransformSecurity

/-! MLWE_PKE_Hash.ec, the FO_MLKEM clone and kg_same. Keep the
transform's independent parameters, replacing exactly the base PKE
operators and their losslessness proofs. -/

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


variable [DecidableEq plaintext] [Fintype plaintext] {key K : Type} [Inhabited key] [Inhabited K]
  (base : FO_UU.Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

noncomputable def transform : FO_UU.Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K) :=
  { base with
    randd := drand
    randd_ll := drand_ll
    kg := drand >>= fun r => pure (kg r)
    kg_ll := by
      rw [is_lossless_iff_expected, SubProbability.expected_bind]
      simp only [expected_pure]
      exact (is_lossless_iff_expected _).mp drand_ll
    enc := enc
    dec := dec }

noncomputable abbrev BasePKE : Scheme := FO_UU.T.BasePKE transform

-- EC: equiv kg_same : TT.BasePKE.kg ~ MLWE_PKE_HASH.kg : true ==> ={res}.
-- Couple in the opposite direction so equiv_rnd can use the pushforward kg.
theorem kg_same :
    equiv[ MLWE_PKE_HASH.kg ~ BasePKE.kg : True ==> ={res} ] := by
  -- EC: proc;rndsem*{2} 0. rnd;auto => />.
  equiv_proc; stmt_wp; equiv_rnd (fun r => kg r); equiv_auto

section
declare module Adv <: Adversary

theorem cpa_same (mem : VariableAssignment) :
    Pr[ PKE.CPA(BasePKE,Adv).main () @ &mem : §res ] =
    Pr[ PKE.CPA(MLWE_PKE_HASH,Adv).main () @ &mem : §res ] := by
  symm
  byequiv; equiv_proc; stmt_inline*
  equiv_call (_ : True); stmt_wp; equiv_rnd; stmt_wp; equiv_rnd;
  equiv_call (_ : True); stmt_wp; equiv_rnd (fun r => kg r); equiv_auto
  have he : FO_UU.T.enc transform = enc := rfl
  have hk : FO_UU.kg transform = (drand >>= fun r => pure (kg r)) := rfl
  have hr : FO_UU.randd transform = drand := rfl
  simp only [he, hk, hr]
  grind

end

section
declare module A <: CORR_ADV

theorem corr_same (mem : VariableAssignment) :
    Pr[ PKE.Correctness_Adv(BasePKE,A).main () @ &mem : §res ] =
    Pr[ PKE.Correctness_Adv(MLWE_PKE_HASH,A).main () @ &mem : §res ] := by
  -- EC: byequiv => //;proc;seq 1 1 : (#pre /\ ={pk,sk});
  -- EC: 1: by conseq />;call kg_same;auto => />. by inline *;sim.
  symm
  byequiv; equiv_proc; stmt_inline*
  stmt_wp; equiv_rnd; stmt_wp; equiv_call (_ : True)
  stmt_wp; equiv_rnd (fun r => kg r); equiv_auto
  have he : FO_UU.T.enc transform = enc := rfl
  have hd : FO_UU.T.dec transform = dec := rfl
  have hk : FO_UU.kg transform = (drand >>= fun r => pure (kg r)) := rfl
  have hr : FO_UU.randd transform = drand := rfl
  simp only [he, hd, hk, hr]
  grind

end

end MLKEM.Security.Specification.MLWE_PKE_Hash
