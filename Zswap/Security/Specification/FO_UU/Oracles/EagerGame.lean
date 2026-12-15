import Zswap.Security.Specification.FO_UU.Oracles.FiniteDistinguisher
import Zswap.Security.Specification.FO_UU.Oracles.RejectionBound

set_option ec.strict true
namespace Zswap.Security.Specification.FO_UU
open GaudisCrypt GaudisCrypt.EC
open scoped Classical

variable {plaintext randomness pkey skey ciphertext : Type}
  [Inhabited plaintext] [Inhabited randomness] [Inhabited pkey]
  [Inhabited skey] [Inhabited ciphertext]
  [DecidableEq plaintext] [Fintype plaintext]
  {key K : Type} [Inhabited key] [Inhabited K]
  (cloneName : String) (params : Params (plaintext := plaintext) (randomness := randomness)
    (pkey := pkey) (skey := skey) (ciphertext := ciphertext) (key := key) (K := K))

module PairU using (O : @Oracle plaintext randomness, H : RO2.RO_T) : KEMROMx2.Oracle_x2 {
  proc init () : Unit {
    _ <- call O.init ();
    _ <- call H.init ();
    return ()
  };
  proc get1 = O.get;
  proc get2 = H.get;
}

module RO_x2E : KEMROMx2.Oracle_x2 {
  proc init = PairU(FunRO,RO2.RO.asRO).init;
  proc get1 = PairU(FunRO,RO2.RO.asRO).get1;
  proc get2 = PairU(FunRO,RO2.RO.asRO).get2;
}

theorem PairU_real : PairU(RO1.RO.asRO,RO2.RO.asRO) = RealRO := by
  rw [realRO_eq, PairU.apply_simp, KEMROMx2.RO_x2.apply_simp]
  simp only [PairU.init.apply_simp, PairU.get1.apply_simp, PairU.get2.apply_simp,
    KEM_ROM_x2.RO_x2.init.apply_simp, KEM_ROM_x2.RO_x2.get1.apply_simp,
    KEM_ROM_x2.RO_x2.get2.apply_simp, Oracle.init.mk_simp, Oracle.get.mk_simp]
  rfl

theorem PairU_eager : PairU(FunRO,RO2.RO.asRO) = RO_x2E := by
  unfold RO_x2E RO_x2E.init RO_x2E.get1 RO_x2E.get2
  simp only [KEMROMx2.Oracle_x2.init, KEMROMx2.Oracle_x2.get1, KEMROMx2.Oracle_x2.get2,
    KEM_ROM_x2.Oracle_x2.init, KEM_ROM_x2.Oracle_x2.get1, KEM_ROM_x2.Oracle_x2.get2,
    KEMROMx2.Oracle_x2.mk, KEM_ROM_x2.Oracle_x2.mk, Module.pair_fst_snd']

section
declare module A <: KEMROMx2.CCA_ADV {-KEMROMx2.CCA.sk, -KEMROMx2.CCA.cstar,
  -RO1.RO.m, -RO1.FRO.m, -RO2.RO.m, -J.PRF.k, -J.RF.m, -FunRO.f}

module DG1 using (O : @Oracle plaintext randomness) : FinTest {
  proc distinguish = Gm1(PairU(O,RO2.RO.asRO),A).main;
}

@[fp_bound] theorem fvP_RO2 : FVP.fvP RO2.RO.asRO ≤ RO2.RO.m.footprint := by fp_module RO2.RO.m
@[fp_bound] theorem fvP_RF : FVP.fvP J.RF ≤ J.RF.m.footprint := by fp_module J.RF.m

-- The distinguisher touches the CCA variables, second oracle and rejection table.
set_option maxHeartbeats 600000 in
@[fp_bound] theorem fvP_DG1 : FVP.fvP DG1 ≤ FVP.fvP A ⊔
    (KEMROMx2.CCA.sk.footprint ⊔ (KEMROMx2.CCA.cstar.footprint ⊔
      (RO2.RO.m.footprint ⊔ J.RF.m.footprint))) := by
  fp_module_mixed (Lens.pair KEMROMx2.CCA.sk
    (Lens.pair KEMROMx2.CCA.cstar (Lens.pair RO2.RO.m J.RF.m)))

end
end Zswap.Security.Specification.FO_UU
