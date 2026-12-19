import MLKEM.Security.Specification.FO_UU.CCA.CCALossless
import MLKEM.Security.Specification.FO_UU.Oracles.EagerBound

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


attribute [local ec_random] dkey_ll dplaintext_ll kg_ll

/-! FO_UU.ec 1498–1509 and 1562–1573. Factor the three simulations
through a test with access to init and get. The lazy oracle and the
ordinary oracle differ on sample, which these tests cannot call. -/

section
declare module E <: FinD {-RO1.RO.m,-T.RO.RO.m}

theorem oracle_copy [Countable randomness] (mem : VariableAssignment) :
    Pr[ FinMain(RO1.RO.asRO,E).main () @ &mem : §res ] =
    Pr[ FinMain(T.RO.RO.asRO,E).main () @ &mem : §res ] := by
  byequiv
  equiv_proc
  equiv_call (_ : §RO1.RO.m{1} = §T.RO.RO.m{2})
  · equiv_proc; ec_auto
  · equiv_proc; equiv_sim; equiv_rnd; ec_auto
  · stmt_inline*; ec_auto

theorem lazy_copy [Countable randomness] (mem : VariableAssignment) :
    Pr[ FinMain(RO1.RO.asRO,E).main () @ &mem : §res ] =
    Pr[ FinMain(T.RO.LRO,E).main () @ &mem : §res ] := by
  byequiv
  equiv_proc
  equiv_call (_ : §RO1.RO.m{1} = §T.RO.RO.m{2})
  · equiv_proc; ec_auto
  · equiv_proc; equiv_sim; equiv_rnd; ec_auto
  · stmt_inline*; ec_auto

end

section
declare module Adv <: T.PKEROM.CORR_ADV {-RO1.RO.m,-RO1.FRO.m,-FunRO.f,-T.RO.RO.m}

-- EC: by byequiv => //;proc;inline *;sim.
theorem corr_copy [Countable randomness] (mem : VariableAssignment) :
    Pr[ T.PKEROM.Correctness_Adv(RO1.RO.asRO,T.TT,Adv).main () @ &mem : §res ] =
    Pr[ T.PKEROM.Correctness_Adv(T.RO.RO.asRO,T.TT,Adv).main () @ &mem : §res ] := by
  rw [corr_test RO1.RO.asRO mem, corr_test T.RO.RO.asRO mem]
  exact oracle_copy(cloneName, params, CorrTest) mem

end

section
declare module Adv <: T.PKEROM.PCVA_ADV {-RO1.RO.m,-RO1.FRO.m,-FunRO.f,-T.RO.RO.m}

-- EC: by byequiv => //;proc;inline *;sim.
theorem ow_copy [Countable randomness] (mem : VariableAssignment) :
    Pr[ T.PKEROM.OW_PCVA(RO1.RO.asRO,T.TT,Adv).main () @ &mem : §res ] =
    Pr[ T.PKEROM.OW_PCVA(T.RO.LRO,T.TT,Adv).main () @ &mem : §res ] := by
  rw [ow_test RO1.RO.asRO mem, ow_test T.RO.LRO mem]
  exact lazy_copy(cloneName, params, OWTest) mem

end
end MLKEM.Security.Specification.FO_UU
