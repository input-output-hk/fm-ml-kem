import Zswap.Security.Specification.FO_UU.Inversion.InversionGame
import Zswap.Security.Specification.FO_UU.Oracles.EagerBound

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


attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

/-! FO_UU.ec 1232–1270, 1319–1346. FinMain supplies the initial
oracle initialization. Run the remainder as a distinguisher to avoid
a second, discarded full-table sample. -/

section
declare module Adv <: T.PKEROM.CORR_ADV {-RO1.RO.m,-RO1.FRO.m,-FunRO.f}

module CorrTest using (H : @Oracle plaintext randomness) : FinTest {
  proc distinguish () : Bool {
    var pk : pkey, sk : pkey × skey, c : ciphertext, m : plaintext, m' : Option plaintext;
    pk, sk <- call T.TT(H).kg ();
    m <- call Adv(H).find ($pk, $sk);
    c <- call T.TT(H).enc ($pk, $m);
    m' <- call T.TT(H).dec ($sk, $c);
    return decide ($m' ≠ some $m)
  };
}

@[fp_bound] theorem fvP_CorrTest : FVP.fvP CorrTest ≤ FVP.fvP Adv := by fp_module

theorem corr_test (H : @Oracle plaintext randomness) (mem : VariableAssignment) :
    Pr[ T.PKEROM.Correctness_Adv(H,T.TT,Adv).main () @ &mem : §res ] =
    Pr[ FinMain(H,CorrTest).main () @ &mem : §res ] := by
  byequiv
  equiv_proc; stmt_inline{2} 1; equiv_sim

theorem corr_goal_eager [Countable randomness] (mem : VariableAssignment) :
    Pr[ T.PKEROM.Correctness_Adv(FunRO,T.TT,Adv).main () @ &mem : §res ] =
    Pr[ T.PKEROM.Correctness_Adv(RO1.RO.asRO,T.TT,Adv).main () @ &mem : §res ] := by
  rw [corr_test FunRO mem, corr_test RO1.RO.asRO mem]
  letI : Module.Declared CorrTest (RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔ FunRO.f.footprint) :=
    ⟨by fp_finite, fvP_CorrTest.trans (by fp_disjoint)⟩
  exact (pr_RO_FunRO_D CorrTest mem).symm

end
section
declare module Adv <: T.PKEROM.PCVA_ADV {-RO1.RO.m,-RO1.FRO.m,-FunRO.f}

module OWTest using (H : @Oracle plaintext randomness) : FinTest {
  proc distinguish () : Bool {
    var pk : pkey, m : plaintext, m' : Option plaintext, b : Bool;
    pk, T.PKEROM.OW_PCVA.sk.intoGlobal <- call T.TT(H).kg ();
    m <$ dplaintext;
    T.PKEROM.OW_PCVA.cc <- call T.TT(H).enc ($pk, $m);
    m' <- call Adv(H,T.PKEROM.OW_PCVA.O(H,T.TT)).find ($pk, $T.PKEROM.OW_PCVA.cc);
    b <- call T.PKEROM.OW_PCVA.O(H,T.TT).pco (($m').getD default, $T.PKEROM.OW_PCVA.cc);
    return if $m' = none then false else $b
  };
}

@[fp_bound] theorem fvP_OWTest : FVP.fvP OWTest ≤ FVP.fvP Adv ⊔
    (T.PKEROM.OW_PCVA.sk.footprint ⊔ T.PKEROM.OW_PCVA.cc.footprint) := by
  fp_module_mixed (Lens.pair T.PKEROM.OW_PCVA.sk T.PKEROM.OW_PCVA.cc)

theorem ow_test (H : @Oracle plaintext randomness) (mem : VariableAssignment) :
    Pr[ T.PKEROM.OW_PCVA(H,T.TT,Adv).main () @ &mem : §res ] =
    Pr[ FinMain(H,OWTest).main () @ &mem : §res ] := by
  byequiv
  equiv_proc; stmt_inline{2} 1; equiv_sim; equiv_rnd; equiv_sim

theorem ow_goal_eager [Countable randomness] (mem : VariableAssignment) :
    Pr[ T.PKEROM.OW_PCVA(FunRO,T.TT,Adv).main () @ &mem : §res ] =
    Pr[ T.PKEROM.OW_PCVA(RO1.RO.asRO,T.TT,Adv).main () @ &mem : §res ] := by
  rw [ow_test FunRO mem, ow_test RO1.RO.asRO mem]
  letI : Module.Declared OWTest (RO1.RO.m.footprint ⊔ RO1.FRO.m.footprint ⊔ FunRO.f.footprint) :=
    ⟨by fp_finite, fvP_OWTest.trans (by fp_disjoint)⟩
  exact (pr_RO_FunRO_D OWTest mem).symm

end
end Zswap.Security.Specification.FO_UU
