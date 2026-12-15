import Zswap.Security.Specification.FO_TT.Recovery.ChallengeBound
import Zswap.Security.Specification.FO_TT.Recovery.ChallengeRecovery
import Zswap.Security.Specification.FO_TT.Reencryption.ReencryptCorrectness
import Zswap.Security.Specification.FO_TT.Match.SpreadBound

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


section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc, -Orclb1.bad, -H_bad_.c} with glob RA


variable [Countable ciphertext]
variable [Countable randomness] [Countable pkey] [Countable skey]

/-- Combine the spread and correctness bounds. The remaining event
is a successful decryption whose message is in the adversary's log. -/
theorem OW_PCVA_before_guess (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ])
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    Pr[ Base.OW_CPA(BasePKE,AdvOW(A)).main () @ &mem : §res ] +
      Pr[ G3(A).main () @ &mem :
        dec (§PKEROM.OW_PCVA.sk).2 §PKEROM.OW_PCVA.cc = some §Gm.m ∧
        FMap.dom §RO.RO.m §Gm.m ] +
      Pr[ PKEROM.Correctness_Adv(RO.RO.asRO,TT,AdvCorr).main () @ &mem : §res ] +
      (qV : ℝ) * gamma := by
  refine (OW_PCVA_gamma mem gamma gs A_count A_ll).trans (add_le_add_left ?_ _)
  refine (G1_G2 mem A_ll).trans (add_le_add ?_ (G2_correctness mem))
  exact (G2_G3 mem A_ll).trans (add_le_add_left (G3_OW_CPA mem) _)

end
end Zswap.Security.Specification.FO_TT
