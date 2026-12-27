import MLKEM.Security.Specification.FO_UU.Oracles.FiniteDistinguisher
import MLKEM.Security.Specification.FO_UU.Oracles.RejectionBound

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

uu_variables

module PairU using (O : @Oracle plaintext randomness, H : RO2.RO_T) : KEMROMx2.Oracle_x2 {
  proc init () : Unit {
    _ <- call O.init ();
    _ <- call H.init ();
    return ()
  };
  proc get1 = O.get;
  proc get2 = H.get;
}

noncomputable def RO_x2E := PairU(FunRO,RO2.RO.asRO)

theorem PairU_real : PairU(RO1.RO.asRO,RO2.RO.asRO) = RealRO := by
  rw [realRO_eq, PairU.apply_simp, KEMROMx2.RO_x2.apply_simp]
  simp only [PairU.init.apply_simp, PairU.get1.apply_simp, PairU.get2.apply_simp,
    KEM_ROM_x2.RO_x2.init.apply_simp, KEM_ROM_x2.RO_x2.get1.apply_simp,
    KEM_ROM_x2.RO_x2.get2.apply_simp, Oracle.init.mk_simp, Oracle.get.mk_simp]
  rfl

theorem PairU_eager : PairU(FunRO,RO2.RO.asRO) = RO_x2E := rfl

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f}

module DG1 using (O : @Oracle plaintext randomness) : FinTest {
  proc distinguish = Gm1(PairU(O,RO2.RO.asRO),A).main;
}

end
end MLKEM.Security.Specification.FO_UU
