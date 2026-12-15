import MLKEM.Security.Specification.Games.OWvsIND

/-! PKE_ROM.ec, theory PKE, OWvsIND.ow_ind (lines 477–507). -/

set_option ec.strict true
namespace MLKEM.Security.Specification.PKE
open GaudisCrypt GaudisCrypt.EC
open scoped Classical
variable {pkey skey plaintext ciphertext : Type}
  [Inhabited pkey] [Inhabited skey] [Inhabited plaintext] [Inhabited ciphertext]
  (cloneName : String) (params : Params (plaintext := plaintext)) [Fintype plaintext]

namespace OWvsIND

-- The list wrapper adds no state of its own to the adversary's footprint.
local instance : Module.GlobBound (BL (plaintext := plaintext) (pkey := pkey)
    (ciphertext := ciphertext)) ⊥ := by
  constructor
  · fp_module
  · refine Footprint.FinitelySupported.mono (G := ⊥) ?_ ?_
    · fp_module
    · fp_finite

section
declare module S <: Scheme {-BOWp.m'',
  -OWL_CPA.pk, -OWL_CPA.sk, -OWL_CPA.m, -OWL_CPA.cc, -OWL_CPA.l,
  -Bowl.m0, -Bowl.m1, -Bowl.pk, -Bowl.l,
  -OW_CPA.pk, -OW_CPA.sk, -OW_CPA.m, -OW_CPA.cc, -OW_CPA.m'}
declare module A <: OW_CPA_ADV {-S, -BOWp.m'',
  -OWL_CPA.pk, -OWL_CPA.sk, -OWL_CPA.m, -OWL_CPA.cc, -OWL_CPA.l,
  -Bowl.m0, -Bowl.m1, -Bowl.pk, -Bowl.l,
  -OW_CPA.pk, -OW_CPA.sk, -OW_CPA.m, -OW_CPA.cc, -OW_CPA.m'}

/-- Single-message recovery is bounded by the CPA advantage of the
singleton-list reduction, the guess probability and the correctness error. -/
theorem ow_ind (m : VariableAssignment) (kg_ll : islossless S.kg)
    (enc_ll : islossless S.enc) (dec_ll : islossless S.dec) (A_ll : islossless A.find) :
    Pr[ OW_CPA(S,A).main () @ &m : §res ] ≤
      2 * (eps_msg + |Pr[ CPA(S,Bowl(BL(A))).main () @ &m : §res ] - 1/2|) +
      Pr[ Correctness_Adv(S,BOWp(S,A)).main () @ &m : §res ] := by
  -- EC: have : Pr[ OW_CPA(S,A).main_perfect() @ &m : res ] <= ...
  suffices Pr[ OW_CPA(S,A).main_perfect () @ &m : §res ] ≤
      2 * (eps_msg + |Pr[ CPA(S,Bowl(BL(A))).main () @ &m : §res ] - 1/2|) by
    -- EC: by move : (ow_perfect S A &m A_ll enc_ll dec_ll);smt().
    have H := ow_perfect m A_ll enc_ll dec_ll
    linarith [(abs_le.mp H).2]
  -- EC: have /= := ow_ind_l S (BL(A)) &m 1 _ kg_ll enc_ll dec_ll _ _ => //.
  have H := ow_ind_l (BL(A)) m 1 (by decide) kg_ll enc_ll dec_ll (by islossless; exact A_ll) (by
    -- EC: by proc;wp;call(_:true);auto;smt().
    hoare_proc; hoare_call (: True ==> True)
    · exact hoareProc_true _
    hoare_auto; intros; split <;> simp)
  -- EC: have -> : Pr[OWL_CPA(S, BL(A)).main() @ &m : OWL_CPA.m \\in OWL_CPA.l] = ...
  have e : Pr[ OWL_CPA(S,BL(A)).main () @ &m : §OWL_CPA.m ∈ §OWL_CPA.l ] =
      Pr[ OW_CPA(S,A).main_perfect () @ &m : §res ] := by
    -- EC: byequiv => //; proc;inline {1} 4; wp. ... by sim.
    byequiv
    equiv_proc; stmt_inline*; stmt_wp
    equiv_call (_ : True); stmt_wp; equiv_call (_ : True)
    equiv_rnd; equiv_call (_ : True)
    ec_auto; ec_progress
    all_goals grind [cases Option]
  simpa only [e,Int.cast_one,one_mul] using H

end
end OWvsIND
end MLKEM.Security.Specification.PKE
