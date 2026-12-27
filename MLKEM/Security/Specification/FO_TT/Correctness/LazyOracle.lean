import MLKEM.Security.Specification.FO_TT.Correctness.CorrectnessLog

/-! FO_TT.ec, lines 398–422. Replace the eager sample operation by
the lazy oracle's no-op, first in the base correctness game, then in B.
Gaudi's RO_LRO_D asks for countable oracle output. A finite randomness
type, including the 32-byte seed, supplies this instance. -/

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

tt_variables

moduletype CorrectnessTest {
  proc distinguish () -> Bool;
}

variable [Countable randomness]
section
declare module A <: PKEROM.CORR_ADV {-RO.RO.m, -RO.FRO.m, -CO1.pk, -CO1.sk,
  -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad}

module DC0 using (O : RO.RO_T) : CorrectnessTest {
  proc distinguish = Base.Correctness_Adv(BasePKE,B(A,O)).main;
}

-- EC: proc distinguish = B(A,O).main. This is an extra procedure of B.
noncomputable abbrev DC1 := Module.app B.main A

theorem corr_movetopke_ro (mem : VariableAssignment) :
    Pr[ Base.Correctness_Adv(BasePKE,B(A,RO.RO.asRO)).main () @ &mem : §res ] =
    Pr[ Base.Correctness_Adv(BasePKE,B(A,RO.LRO)).main () @ &mem : §res ] := by
  -- EC: byequiv (_: ={glob B} /\ ={glob A} /\ ={glob RO.RO} ==> ={res}) => //.
  -- EC: proc*. by call (RO.FullEager.RO_LRO_D(DC0) _); 1: by rewrite (randd_ll).
  -- The alias denotes the game procedure, so byequiv can use the library result directly.
  have H := RO.FullEager.RO_LRO_D(DC0.distinguish) (fun _ => randd_ll)
  simp only [DC0.distinguish.apply_simp] at H
  byequiv H

theorem corr_movetob_ro (mem : VariableAssignment) :
    Pr[ (Module.app DC1 RO.RO.asRO) () @ &mem : §res ] =
    Pr[ (Module.app DC1 RO.LRO) () @ &mem : §res ] := by
  -- EC: byequiv (_: ={glob B} /\ ={glob A} /\ ={glob RO.RO} ==> ={res}) => //.
  -- EC: proc*. by call (RO.FullEager.RO_LRO_D(DC1) _); 1: by rewrite (randd_ll).
  -- The alias denotes the game procedure, so byequiv can use the library result directly.
  byequiv (RO.FullEager.RO_LRO_D(DC1) (fun _ => randd_ll))
end
end MLKEM.Security.Specification.FO_TT
