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

/-! FO_MLKEM.ec, CCAL. The two-oracle scheme now shares the
challenge variables of the single-oracle CCA game. -/

module CCAL.O using (O1 : RO1.RO_T, O2 : RO2.RO_T) :
    (KEM.CCA_ORC (ciphertext := ciphertext) (key := key)) {
  proc dec (c : ciphertext) : (Option key) {
    var k : Option key;
    k <- none;
    if (some $c ≠ $KEMROM.CCA.cstar) {
      k <- call UU_L(O1,O2).dec ($KEMROM.CCA.sk, $c);
    }
    return $k
  };
}

module CCAL using (O1 : RO1.RO_T, O2 : RO2.RO_T, A : KEMROMx2.CCA_ADV) {
  proc main () : Bool {
    var pk : pkey, k1 : key, ck0 : ciphertext × key, b : Bool, b' : Bool;
    _ <- call O1.init ();
    _ <- call O2.init ();
    KEMROM.CCA.cstar <- none;
    pk, KEMROM.CCA.sk.intoGlobal <- call UU_L(O1,O2).kg ();
    k1 <$ dkey;
    b <$ dbool;
    ck0 <- call UU_L(O1,O2).enc ($pk);
    KEMROM.CCA.cstar <- some ($ck0).1;
    b' <- call A(KEMROMx2.RO_x2(O1,O2),CCAL.O(O1,O2)).guess
      ($pk, ($ck0).1, if $b then $k1 else ($ck0).2);
    return decide ($b' = $b)
  };
}

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -KEMROM.CCA.sk, -KEMROM.CCA.cstar, -RO1.RO.m, -RO1.FRO.m, -RO2.FRO.m, -RO2.RO.m}

-- The simulation inlines both decryption implementations and the challenge.
set_option maxHeartbeats 1100000 in
theorem go_parametric_lro [Countable ciphertext] (mem : VariableAssignment) :
    Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] =
    Pr[ CCAL(RO1.LRO,RO2.LRO,A).main () @ &mem : §res ] := by
  -- EC: proc;call(: ={RO1.RO.m,RO2.RO.m} /\ (glob KEMROMx2.CCA){1} = (glob CCA){2}).
  byequiv
  equiv_proc
  equiv_call (_ : ={RO1.RO.m,RO2.RO.m} ∧ §KEMROMx2.CCA.sk{1} = §KEMROM.CCA.sk{2} ∧
    §KEMROMx2.CCA.cstar{1} = §KEMROM.CCA.cstar{2})
  · equiv_proc; stmt_sp; stmt_if
    · ec_auto
    · stmt_inline*; stmt_sp; stmt_if
      · ec_auto
      · equiv_seq 7 6 : (={RO1.RO.m,RO2.RO.m,sk,c0} ∧ ={glob A} ∧ §m'{1} = §rv{2} ∧
          (§rv{2} ≠ none → §m'{1} = §m'{2}) ∧
          §KEMROMx2.CCA.sk{1} = §KEMROM.CCA.sk{2} ∧
          §KEMROMx2.CCA.cstar{1} = §KEMROM.CCA.cstar{2})
        · ec_auto; ec_progress
        stmt_if
        · ec_auto
        · ec_auto
        · ec_auto; ec_progress
      · stmt_sp; stmt_if
        · ec_auto
        · ec_auto
        · ec_auto; ec_progress
    · ec_auto
  · equiv_proc; ec_auto
  · equiv_proc; ec_auto
  · stmt_inline*; ec_auto
    simp [FMap.mem_empty]
    simp (disch := fp_disjoint) only [touched_set_of_le_compl]
    ec_progress

module DKK1 using (G1 : RO1.RO_T) {
  proc distinguish = CCAL(G1,RO2.LRO,A).main;
}

module DKK2 using (G2 : RO2.RO_T) {
  proc distinguish = CCAL(RO1.RO.asRO,G2,A).main;
}

-- Normalize the complete CCA game with the adversary's oracle pair.
@[fp_bound] theorem fvP_DKK1 : FVP.fvP DKK1.distinguish ≤ FVP.fvP A ⊔
    (KEMROM.CCA.sk.footprint ⊔ (KEMROM.CCA.cstar.footprint ⊔ RO2.RO.m.footprint)) := by
  fp_module_mixed (Lens.pair KEMROM.CCA.sk (Lens.pair KEMROM.CCA.cstar RO2.RO.m))

-- Normalize the complete CCA game with the adversary's oracle pair.
set_option maxHeartbeats 650000 in
@[fp_bound] theorem fvP_DKK2 : FVP.fvP DKK2.distinguish ≤ FVP.fvP A ⊔
    (KEMROM.CCA.sk.footprint ⊔ (KEMROM.CCA.cstar.footprint ⊔ RO1.RO.m.footprint)) := by
  fp_module_mixed (Lens.pair KEMROM.CCA.sk (Lens.pair KEMROM.CCA.cstar RO1.RO.m))

/-- FO_MLKEM.ec. Apply the two lazy oracle equivalences directly to
the initialized distinguishers, which already include both init calls. -/
theorem go_parametric [Countable ciphertext] [Countable randomness] [Countable key] (mem : VariableAssignment) :
    Pr[ KEMROMx2.CCA(KEMROMx2.RO_x2(RO1.RO.asRO,RO2.RO.asRO),UU,A).main () @ &mem : §res ] =
    Pr[ CCAL(RO1.RO.asRO,RO2.RO.asRO,A).main () @ &mem : §res ] := by
  -- EC: rewrite go_parametric_lro.
  rw [go_parametric_lro mem]
  symm
  trans Pr[ CCAL(RO1.RO.asRO,RO2.LRO,A).main () @ &mem : §res ]
  · -- EC: apply(RO2.FullEager.RO_LRO (DKK2) _).
    byequiv
    have H := RO2.FullEager.RO_LRO_D DKK2.distinguish (fun _ => dkey_ll)
    simp only [DKK2.distinguish.apply_simp] at H
    refine prhlProc_conseq H ?_ ?_
    · rintro _ _ _ _ h; simp_all
    · rintro _ _ _ _ h; simp_all
  · -- EC: apply(RO1.FullEager.RO_LRO (DKK1) _).
    byequiv
    have H := RO1.FullEager.RO_LRO_D DKK1.distinguish (fun _ => randd_ll)
    simp only [DKK1.distinguish.apply_simp] at H
    refine prhlProc_conseq H ?_ ?_
    · rintro _ _ _ _ h; simp_all
    · rintro _ _ _ _ h; simp_all

end
end MLKEM.Security.Specification.FO_UU
