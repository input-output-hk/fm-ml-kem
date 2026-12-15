import MLKEM.Security.Specification.FO_MLKEM.FO_MLKEM

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

attribute [local ec_random] dK_ll dkey_ll dplaintext_ll randd_ll


module DC1 using (G1 : RO1.RO_T) {
  proc distinguish = Correctness_L(G1,RO2.LRO).main;
}

module DC2 using (G2 : RO2.RO_T) {
  proc distinguish = Correctness_L(RO1.RO.asRO,G2).main;
}

@[fp_bound] theorem fvP_DC1 : FVP.fvP DC1.distinguish ≤ RO2.RO.m.footprint := by
  fp_module RO2.RO.m

@[fp_bound] theorem fvP_DC2 : FVP.fvP DC2.distinguish ≤ RO1.RO.m.footprint := by
  fp_module RO1.RO.m

/-- FO_MLKEM.ec. Apply the two lazy oracle equivalences directly to
the initialized distinguishers, which already include both init calls. -/
theorem go_parametric_corr [Countable randomness] [Countable key] (mem : VariableAssignment) :
    Pr[ KEMROMx2.Correctness(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU).main () @ &mem : §res ] =
    Pr[ Correctness_L(RO1.RO.asRO,RO2.RO.asRO).main () @ &mem : §res ] := by
  -- EC: rewrite go_parametric_corr_lro.
  rw [go_parametric_corr_lro mem]
  symm
  trans Pr[ Correctness_L(RO1.RO.asRO,RO2.LRO).main () @ &mem : §res ]
  · -- EC: apply(RO2.FullEager.RO_LRO (DC2) _).
    byequiv
    have H := RO2.FullEager.RO_LRO_D DC2.distinguish (fun _ => dkey_ll)
    simp only [DC2.distinguish.apply_simp] at H
    refine prhlProc_conseq H ?_ ?_
    · rintro _ _ _ _ h; simp_all
    · rintro _ _ _ _ h; simp_all
  · -- EC: apply(RO1.FullEager.RO_LRO (DC1) _).
    byequiv
    have H := RO1.FullEager.RO_LRO_D DC1.distinguish (fun _ => randd_ll)
    simp only [DC1.distinguish.apply_simp] at H
    refine prhlProc_conseq H ?_ ?_
    · rintro _ _ _ _ h; simp_all
    · rintro _ _ _ _ h; simp_all

end MLKEM.Security.Specification.FO_UU
