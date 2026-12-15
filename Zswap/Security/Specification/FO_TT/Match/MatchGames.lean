import Zswap.Security.Specification.FO_TT.Validity.CiphertextHybrid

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


/-! FO_TT.ec 1307–1342. The selected query returns false in both
right-hand games. Only the first records a successful re-encryption. -/
module_var Orclb1.bad : Bool
module_var H_bad_.c : ℤ

module Orclb1 : Hybrid0.Orclb {
  proc leaks = Orclb_(RO.RO.asRO).leaks;
  proc orclL = Orclb_(RO.RO.asRO).orclL;
  proc orclR (x : plaintext × (pkey × skey) × ciphertext) : Bool {
    var r : randomness;
    r <- call RO.RO.asRO.get (($x).1);
    Orclb1.bad <- ($Orclb1.bad || decide (enc $r ($x).2.1.1 ($x).1 = ($x).2.2));
    return false
  };
}

module Orclb2 using (O : RO.RO_T) : Hybrid0.Orclb {
  proc leaks = Orclb_(O).leaks;
  proc orclL = Orclb_(O).orclL;
  proc orclR (x : plaintext × (pkey × skey) × ciphertext) : Bool {
    _ <- call O.sample (($x).1);
    return false
  };
}

@[fp_bound] theorem fvP_Orclb1 : FVP.fvP Orclb1 ≤ RO.RO.m.footprint ⊔ Orclb1.bad.footprint := by
  fp_module (Lens.pair RO.RO.m Orclb1.bad)
@[fp_bound] theorem fvP_Orclb2 : FVP.fvP Orclb2 ≤ ⊥ := by
  fp_module

section
declare module HA <: Hybrid0.AdvOrclb {-RO.RO.m, -Orclb1.bad, -RO.FRO.m, -H_bad_.c} with glob RA
module H_bad_ using (B : Hybrid0.Adv) : Hybrid0.Adv {
  proc main () : Bool {
    var b : Bool;
    Orclb1.bad <- false;
    H_bad_.c <- 0;
    b <- call B.main ();
    return $b
  };
}

module D using (O : RO.RO_T) {
  proc distinguish = HA(Orclb_(O),Hybrid0.R(Orclb2(O))).main;
}

@[fp_bound] theorem fvP_D : FVP.fvP D.distinguish ≤ FVP.fvP HA := by
  fp_module

variable [Countable randomness]
theorem D_lazy (mem : VariableAssignment) :
    Pr[ HA(Orclb_(RO.RO.asRO),Hybrid0.R(Orclb2(RO.RO.asRO))).main () @ &mem : §res ] =
    Pr[ HA(Orclb_(RO.LRO),Hybrid0.R(Orclb2(RO.LRO))).main () @ &mem : §res ] := by
  -- EC: by byequiv(RO_LRO_D (D(HA)) _) => // *; apply randd_ll.
  byequiv
  letI := Footprint.Restricted.glob_declared HA (S := RO.RO.m.footprint ⊔
    Orclb1.bad.footprint ⊔ RO.FRO.m.footprint ⊔ H_bad_.c.footprint)
  have H := RO.FullEager.RO_LRO_D D.distinguish (fun _ => randd_ll)
  simp only [D.distinguish.apply_simp] at H
  refine prhlProc_conseq H ?_ ?_
  · rintro _ _ _ _ h; simp_all
  · rintro _ _ _ _ h; simp_all

end
end Zswap.Security.Specification.FO_TT
