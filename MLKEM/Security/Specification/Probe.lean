import MLKEM.Security.Specification.Statements

/-! Exercise the concrete statement with stateless and stateful adversaries.
Each compares the challenge key to one oracle response. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.Formosa
open GaudisCrypt GaudisCrypt.EC Models.Gaudi
open scoped Classical
variable [p : Models.Gaudi.Params]

module Probe using (H : Games.Hash, D : (KEM.CCA_ORC (ciphertext := Ciphertext) (key := Seed))) :
    (KEM.Adversary (pkey := PublicKey) (key := Seed) (ciphertext := Ciphertext)) {
  proc guess (_pk : PublicKey, _c : Ciphertext, k : Seed) : Bool {
    var kr : Reply;
    kr <- call H.get (($k,$k));
    return decide (($kr).1 = $k)
  };
}

theorem probe_empty : FVP.fvP Probe ≤ ⊥ := by fp_module

omit p in
private theorem empty_restriction (S : Footprint VariableAssignment) :
    Footprint.Restricted ⊥ S := ⟨.bot, bot_le⟩

private theorem probe_declared (S : Footprint VariableAssignment) :
    Module.Declared Probe S := by
  exact ⟨by rw [le_bot_iff.mp probe_empty]; exact .bot, probe_empty.trans bot_le⟩

private theorem probe_glob : Module.ECGlob Probe ⊥ :=
  ⟨by rw [le_bot_iff.mp probe_empty]; exact .bot, probe_empty, ⊥, .bot, bot_le⟩

variable [Keccak]

theorem probe_instance (impl : Operations) (src : Secure impl) :
    ∃ R : Concrete, ∀ (mem : VariableAssignment) (failprob hsadv prfadv : ℝ),
      Premises R mem failprob hsadv prfadv →
      Games.advantage impl Probe mem ≤ bound 1 R mem failprob hsadv prfadv := by
  have H := src 1 (by norm_num)
  unfold FO_UU.Applies at H
  specialize @H Probe ⊥ (probe_declared _) probe_glob (empty_restriction _)
    (empty_restriction _) (empty_restriction _)
  refine ⟨_, H ?_ ?_ (empty_restriction _)⟩
  · intro H0 _ D _
    clear H src
    hoare_proc; stmt_inline*; stmt_wp
    hoare_call (: True ==> True) / (FO_UU.CountH.c_h "MLKEM.FO")
    all_goals first | exact hoareProc_true _ | ec_auto
  · intro H0 _ D _ hD hH
    clear H src
    islossless
    exact hH

-- The running parity makes both reading and updating the private bit observable.
module_var StatefulProbe.parity : Bool

module StatefulProbe using (H : Games.Hash, D : (KEM.CCA_ORC (ciphertext := Ciphertext) (key := Seed))) :
    (KEM.Adversary (pkey := PublicKey) (key := Seed) (ciphertext := Ciphertext)) {
  proc guess (_pk : PublicKey, _c : Ciphertext, k : Seed) : Bool {
    var kr : Reply;
    kr <- call H.get (($k,$k));
    StatefulProbe.parity <- ($StatefulProbe.parity != decide (($kr).1 = $k));
    return $StatefulProbe.parity
  };
}

@[fp_bound] private theorem stateful_fv :
    FVP.fvP StatefulProbe ≤ StatefulProbe.parity.footprint := by
  fp_module StatefulProbe.parity

private theorem stateful_glob :
    Module.ECGlob StatefulProbe StatefulProbe.parity.footprint :=
  ⟨by fp_finite, stateful_fv, _, by fp_finite, Footprint.le_glob _⟩

theorem stateful_probe_instance (impl : Operations) (src : Secure impl) :
    ∃ R : Concrete, ∀ (mem : VariableAssignment) (failprob hsadv prfadv : ℝ),
      Premises R mem failprob hsadv prfadv →
      Games.advantage impl StatefulProbe mem ≤ bound 1 R mem failprob hsadv prfadv := by
  have H := src 1 (by norm_num)
  unfold FO_UU.Applies FO_UU.adapterState at H
  specialize @H StatefulProbe StatefulProbe.parity.footprint
    ⟨by fp_finite, stateful_fv.trans (by fp_disjoint)⟩ stateful_glob
    ⟨by fp_finite, by fp_disjoint⟩ ⟨by fp_finite, by fp_disjoint⟩
    ⟨by fp_finite, by fp_disjoint⟩
  refine ⟨_, H ?_ ?_ ⟨by fp_finite, by fp_disjoint⟩⟩
  · intro H0 _ D _
    clear H src
    hoare_proc; stmt_inline*; stmt_wp
    hoare_call (: True ==> True) / (FO_UU.CountH.c_h "MLKEM.FO")
    all_goals first | exact hoareProc_true _ | ec_auto
  · intro H0 _ D _ hD hH
    clear H src
    -- After the assignment, only the lossless oracle call remains.
    phoare_proc; stmt_wp
    intro σ _
    exact Stmt.call_wp_one hH _ _ σ

/-- Sanity check only. There are simultaneous upper bounds for the
finite collection of real numbers, with no claim that they are small. -/
theorem premises_exist (R : Concrete) (mem : VariableAssignment) :
    ∃ b : ℝ, Premises R mem b b b := by
  suffices ∀ᶠ b : ℝ in Filter.atTop, Premises R mem b b b from this.exists
  unfold Premises generatorBounds
  repeat' first | apply Filter.Eventually.and | exact Filter.eventually_ge_atTop _

end MLKEM.Security.Specification.Formosa
