import GaudisCrypt.Lib.EC.AdvAbsVal
import GaudisCrypt.Logic.PHoareExactTactics
import GaudisCrypt.Logic.PHoareRnd
import GaudisCrypt.Logic.ECIf
import GaudisCrypt.Logic.ECProgress
import GaudisCrypt.Logic.ECConseq
import GaudisCrypt.Logic.CallSpec
import GaudisCrypt.Logic.ByPr

/-! EasyCrypt theories/crypto/LorR.eca, specialized to the unit input
of the PKE_ROM and KEM_ROM clones. Gaudi uses a nullary signature for ().
The two procedures can share state. Only the right one needs to have
total mass one at the specified input and memory. -/

set_option ec.strict true

namespace MLKEM.Security.Specification.LorR
open GaudisCrypt GaudisCrypt.EC

abbrev A := procmod () → Bool

module RandomLR using (L : A, R : A) {
  proc main () : Bool {
    var b : Bool, r : Bool;
    b <$ dbool;
    if ($b) {
      r <- call L ();
    } else {
      r <- call R ();
    }
    return decide ($b = $r)
  };
}

section
/-- EC's pr_AdvLR_AdvRndLR. Exact pHL seq splits directly on the local coin.
This combines EC's Aux, mu_split and two half-probability calculations.
All globals are unchanged by the toss, so the two bypr
goals hold by substitution without any module restrictions. -/
theorem pr_AdvLR_AdvRndLR (L R : A) (m : VariableAssignment)
    (Hll : Pr[ R () @ &m : True ] = 1) :
    |Pr[ L () @ &m : §res ] - Pr[ R () @ &m : §res ]| =
      2 * |Pr[ RandomLR(L,R).main () @ &m : §res ] - 1/2| := by
  -- EC: have -> : Pr[Aux.main() @ &m : res] = ... by rewrite Pr [mu_split Aux.b].
  have split : Pr[ RandomLR(L,R).main () @ &m : §res ] =
      1/2 * Pr[ L () @ &m : §res ] + 1/2 * Pr[ R () @ &m : ¬ §res ] := by
    -- EC: byphoare ... proc. seq 1 : (Aux.b = true /\ x = x') (1%r/2%r) p ...
    byphoare
    phoare_proc
    phoare_seq 1 : (§b) (1/2) (Pr[ L () @ &m : §res ])
      (1/2) (Pr[ R () @ &m : ¬ §res ]) (§allGlobals = m)
    case invariant => hoare_auto
    -- EC: by rnd (pred1 true); skip => />; rewrite dbool1E.
    case first_E =>
      phoare_rnd (pred1 true); phoare_auto
      simp [mu_pred1, dbool1E_mu1, pred1]
    -- EC: by rnd (pred1 false); skip => />; rewrite dbool1E.
    case first_notE =>
      phoare_rnd (pred1 false); phoare_auto
      simp [mu_pred1, dbool1E_mu1, pred1]
    -- EC: if; last by (conseq (_: false ==> _); 1:by smt()); auto.
    -- EC: call (_: x = x' /\ glob L = (glob L){m} ==> res); last by auto.
    case second_E =>
      stmt_rcondt 1
      · hoare_auto
      phoare_call (?leftSpec : phoare[ L () : §allGlobals = m ==> §res ] =
        (ENNReal.ofReal (Pr[ L () @ &m : §res ])))
      · rw [phoareStmt_skip_iff]
        intro σ h
        simp_all [Lens.set_get, Lens.get_of_disjoint_set]
      · bypr
        rintro ⟨⟩ g rfl
        rfl
    -- EC: if; first by (conseq (_: false ==> _); 1:by smt()); auto.
    -- EC: call (_: x = x' /\ glob R = (glob R){m} ==> !res); last by auto.
    case second_notE =>
      stmt_rcondf 1
      · hoare_auto
      phoare_call (?rightSpec : phoare[ R () : §allGlobals = m ==> ¬ §res ] =
        (ENNReal.ofReal (Pr[ R () @ &m : ¬ §res ])))
      · rw [phoareStmt_skip_iff]
        intro σ h
        simp_all [Lens.set_get, Lens.get_of_disjoint_set]
      · bypr
        rintro ⟨⟩ g rfl
        rfl
  -- EC: rewrite Pr [mu_not] Hll /#.
  rw [split, Procedure.toReal_Pr_not, Hll]
  rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
  congr 1
  ring

end
end MLKEM.Security.Specification.LorR
