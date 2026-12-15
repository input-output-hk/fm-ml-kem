import MLKEM.Security.Specification.FO_TT.Correctness.CorrectnessLog

/-! FO_TT.ec, lines 398–422. Replace the eager sample operation by
the lazy oracle's no-op, first in the base correctness game, then in B.
Gaudi's RO_LRO_D asks for countable oracle output. A finite randomness
type, including the 32-byte seed, supplies this instance. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext))

variable [Countable randomness]
section
declare module A <: PKEROM.CORR_ADV {-RO.RO.m, -RO.FRO.m, -CO1.pk, -CO1.sk,
  -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad}

module DC0 using (O : RO.RO_T) {
  proc distinguish = Base.Correctness_Adv(BasePKE,B(A,O)).main;
}

-- EC: proc distinguish = B(A,O).main. This is an extra procedure of B.
noncomputable abbrev DC1 := Module.app B.main A

@[fp_bound] theorem fvP_DC0 : FVP.fvP DC0.distinguish ≤ FVP.fvP A ⊔
    (CO1.pk.footprint ⊔ (CO1.sk.footprint ⊔ (CO1.counter.footprint ⊔
      (CO1.i.footprint ⊔ (CO1.queried.footprint ⊔ CO1.bad.footprint))))) := by
  fp_module (Lens.pair CO1.pk (Lens.pair CO1.sk (Lens.pair CO1.counter
    (Lens.pair CO1.i (Lens.pair CO1.queried CO1.bad)))))

theorem corr_movetopke_ro (mem : VariableAssignment) :
    Pr[ Base.Correctness_Adv(BasePKE,B(A,RO.RO.asRO)).main () @ &mem : §res ] =
    Pr[ Base.Correctness_Adv(BasePKE,B(A,RO.LRO)).main () @ &mem : §res ] := by
  -- EC: byequiv ... proc*. by call (RO.FullEager.RO_LRO_D ... _).
  -- The alias is the procedure itself. Use consequence to restrict
  -- the library's equality of results and globals to the game event.
  byequiv
  have H := RO.FullEager.RO_LRO_D DC0.distinguish (fun _ => randd_ll)
  simp only [DC0.distinguish.apply_simp] at H
  refine prhlProc_conseq H ?_ ?_
  · rintro _ _ _ _ h; simp_all
  · rintro _ _ _ _ h; simp_all

@[fp_bound] theorem fvP_DC1 : FVP.fvP DC1 ≤ FVP.fvP A ⊔
    (CO1.pk.footprint ⊔ (CO1.sk.footprint ⊔ (CO1.counter.footprint ⊔
      (CO1.i.footprint ⊔ (CO1.queried.footprint ⊔ CO1.bad.footprint))))) := by
  fp_module (Lens.pair CO1.pk (Lens.pair CO1.sk (Lens.pair CO1.counter
    (Lens.pair CO1.i (Lens.pair CO1.queried CO1.bad)))))

theorem corr_movetob_ro (mem : VariableAssignment) :
    Pr[ (Module.app DC1 RO.RO.asRO) () @ &mem : §res ] =
    Pr[ (Module.app DC1 RO.LRO) () @ &mem : §res ] := by
  -- EC: byequiv ... proc*. by call (RO.FullEager.RO_LRO_D ... _).
  -- The alias is the procedure itself. Use consequence to restrict
  -- the library's equality of results and globals to the game event.
  byequiv
  have H := RO.FullEager.RO_LRO_D DC1 (fun _ => randd_ll)
  refine prhlProc_conseq H ?_ ?_
  · rintro _ _ _ _ h; simp_all
  · rintro _ _ _ _ h; simp_all
end
end MLKEM.Security.Specification.FO_TT
