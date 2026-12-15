import Zswap.Security.Specification.FO_TT.Correctness.CorrectnessLog
import Zswap.Security.Specification.Probability.PlugAndPray

/-! FO_TT.ec, lines 316–324 and the PBound step in corr_pnp (744–776).
We isolate the probability identity before the move to adversary B. -/

set_option ec.strict true
namespace Zswap.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))

-- EC: local clone import PlugAndPray as PAPC with ...
clone Zswap.Security.Specification.PlugAndPray as PAPC with
  type tval <- ℤ, type tin <- Unit, type tres <- Unit,
  op indices <- range 0 (qHC + 1)
  proof * by
    have h : (0 : ℤ) ∈ range 0 (qHC + 1) := by
      rw [mem_range]
      have := ge0_qHC
      omega
    intro e
    rw [e] at h
    exact List.not_mem_nil h

-- A unary unit input is the representation used by the generic library.
abbrev Nullary := procmod () → Unit

module WithUnit using (G : Nullary) : PAPC.Game {
  proc main (_u : Unit) : Unit {
    _ <- call G ();
    return ()
  };
}

noncomputable abbrev Logged (A : PKEROM.CORR_ADV) : PAPC.Game :=
  Module.app WithUnit (Correctness_Adv1(RO.RO.asRO,A).main)

noncomputable def failure (g : VariableAssignment) (msg : plaintext) : Prop :=
  some msg ≠ dec (CO1.sk.get g)
    (enc (oget (FMap.get (RO.RO.m.get g) msg)) (CO1.pk.get g) msg)

-- EC: pose phi := fun (g: (glob Correctness_Adv1(RO.RO,A))) (_:unit) => ...
noncomputable def phi (g : VariableAssignment) (_ : Unit) : Prop :=
  ∃ msg ∈ CO1.queried.get g, failure g msg

-- EC: pose psi := fun (g: (glob Correctness_Adv1(RO.RO,A))) (_:unit) => ...
noncomputable def psi (g : VariableAssignment) (_ : Unit) : ℤ :=
  let i := GaudisCrypt.EC.find (fun msg => decide (failure g msg)) (CO1.queried.get g)
  if 0 ≤ i ∧ i < qHC + 1 then i else 0

theorem logged_eq (A : PKEROM.CORR_ADV) (mem : VariableAssignment) :
    Pr[ Correctness_Adv1(RO.RO.asRO,A).main () @ &mem : phi §allGlobals §res ] =
    Pr[ Logged(A).main (()) @ &mem : phi §allGlobals §res ] := by
  byequiv
  equiv_proc
  stmt_inline{2} 0
  equiv_sim

theorem guess_log (A : PKEROM.CORR_ADV) (mem : VariableAssignment) :
    Pr[ Correctness_Adv1(RO.RO.asRO,A).main () @ &mem : phi §allGlobals §res ] =
    ((qHC : ℝ) + 1) * Pr[ PAPC.Guess((Logged A)).main (()) @ &mem :
      phi §allGlobals (§res).2 ∧ (§res).1 = psi §allGlobals (§res).2 ] := by
  -- EC: have := PAPC.PBound (Correctness_Adv1(RO.RO,A)) phi psi tt &m _.
  -- PBound_mult has already performed the division and rearrangement.
  rw [logged_eq, PAPC.PBound_mult (Logged A) phi psi () mem]
  · have hc : PAPC.card = qHC + 1 := by
      change size (undup (range 0 (qHC + 1))) = _
      -- EC: rewrite undup_id 1:iota_uniq size_iota /=.
      rw [undup_range, size_range]
      have := ge0_qHC
      omega
    rw [hc, Int.cast_add, Int.cast_one]
  · -- EC: smt (ge0_qHC mem_iota).
    intro g o _
    change psi g o ∈ range 0 (qHC + 1)
    rw [mem_range]
    have := ge0_qHC
    unfold psi; dsimp only; split <;> omega

section
declare module A <: PKEROM.CORR_ADV {-RO.RO.m, -RO.FRO.m, -CO1.pk, -CO1.sk,
  -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad}

/-- The result through the guess step. The guessed index is drawn after
the logged execution. The comparison with the game guessing before the
execution is proved in `corr_preparepnp` in Correctness.lean. -/
theorem corr_guess_bound (mem : VariableAssignment) :
    Pr[ PKEROM.Correctness_Adv(RO.RO.asRO,TT,A).main () @ &mem : §res ] ≤
    ((qHC : ℝ) + 1) * Pr[ PAPC.Guess((Logged A)).main (()) @ &mem :
      phi §allGlobals (§res).2 ∧ (§res).1 = psi §allGlobals (§res).2 ] := by
  rw [← guess_log]
  exact corr_generalize mem

end
end Zswap.Security.Specification.FO_TT
