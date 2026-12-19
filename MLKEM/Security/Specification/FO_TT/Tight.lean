import MLKEM.Security.Specification.FO_TT.Recovery.ListBound
import MLKEM.Security.Specification.FO_TT.Conclusion

set_option ec.strict true
namespace MLKEM.Security.Specification.FO_TT
open GaudisCrypt GaudisCrypt.EC
open scoped Classical Recovery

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
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc, -Orclb1.bad, -H_bad_.c,
  -Base.OWL_CPA.pk, -Base.OWL_CPA.sk, -Base.OWL_CPA.m, -Base.OWL_CPA.cc, -Base.OWL_CPA.l,
  -Base.OWvsIND.Bowl.m0, -Base.OWvsIND.Bowl.m1, -Base.OWvsIND.Bowl.pk, -Base.OWvsIND.Bowl.l,
  -Base.BOWp.m''} with glob RA

variable [Countable ciphertext]
variable [Countable randomness] [Countable pkey] [Countable skey]

attribute [local ec_random] kg_ll randd_ll

-- Resolve the nested module restrictions in the OWvsIND application.
set_option synthInstance.maxSize 2048 in
theorem pre_conclusion_cpa (mem : VariableAssignment) (gamma : ℝ) (gs : gamma_spread_ok gamma)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ])
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    2 * |Pr[ Base.CPA(BasePKE,Base.OWvsIND.Bowl(Base.OWvsIND.BL(AdvOW(A)))).main () @ &mem : §res ] - 1/2| +
    2 * |Pr[ Base.CPA(BasePKE,Base.OWvsIND.Bowl(AdvOWL_query(A))).main () @ &mem : §res ] - 1/2| +
    Pr[ Base.Correctness_Adv(BasePKE,Base.BOWp(BasePKE,AdvOW(A))).main () @ &mem : §res ] +
    Pr[ PKEROM.Correctness_Adv(RO.RO.asRO,TT,AdvCorr).main () @ &mem : §res ] +
    (qV : ℝ) * gamma + 2 * ((qH + qP + 1 : ℤ) : ℝ) * Base.eps_msg := by
  -- EC: move: ... (G3_OW_CPA &m) (G3_CPA_query &m A_count A_ll).
  have h := OW_PCVA_before_guess(cloneName, params, A, RA) mem gamma gs A_count A_ll
  have q := G3_CPA_query mem A_count A_ll
  -- EC: have ow2ind := OWvsIND.ow_ind BasePKE (AdvOW(A)) &m _ _ _ _; 1..3: by islossless.
  have ow2ind := Base.OWvsIND.ow_ind BasePKE (AdvOW(A))
    mem (by islossless) (by islossless) (by islossless) ?find
  case find =>
    -- EC: apply (A_ll (CountH(RO.RO)) (CountO(O_AdvOW))).
    islossless
    apply A_ll((_), (_))
    all_goals islossless
  rw [Int.cast_add, Int.cast_one]
  linarith only [h, q, ow2ind]

end

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc, -Orclb1.bad, -H_bad_.c,
  -Base.OWL_CPA.pk, -Base.OWL_CPA.sk, -Base.OWL_CPA.m, -Base.OWL_CPA.cc, -Base.OWL_CPA.l,
  -Base.OWvsIND.Bowl.m0, -Base.OWvsIND.Bowl.m1, -Base.OWvsIND.Bowl.pk, -Base.OWvsIND.Bowl.l,
  -Base.BOWp.m'', -CO1.pk, -CO1.sk, -CO1.counter, -CO1.i, -CO1.queried, -CO1.bad} with glob RA

variable [Countable ciphertext]
variable [Countable randomness] [Countable pkey] [Countable skey]

/-- FO_TT.ec 2162–2201. Tight reduction to two CPA games, two
correctness games, the spread term and uniform-message guessing. -/
theorem conclusion_cpa (mem : VariableAssignment) (gamma : ℝ)
    (counts : qH + qP + 1 = qHC) (small : qHC < (Fintype.card plaintext : ℤ) - 1)
    (gs : gamma_spread_ok gamma)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ])
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ PKEROM.OW_PCVA(RO.LRO,TT,A).main () @ &mem : §res ] ≤
    2 * |Pr[ Base.CPA(BasePKE,Base.OWvsIND.Bowl(Base.OWvsIND.BL(AdvOW(A)))).main () @ &mem : §res ] - 1/2| +
    2 * |Pr[ Base.CPA(BasePKE,Base.OWvsIND.Bowl(AdvOWL_query(A))).main () @ &mem : §res ] - 1/2| +
    Pr[ Base.Correctness_Adv(BasePKE,Base.BOWp(BasePKE,AdvOW(A))).main () @ &mem : §res ] +
    ((qH + qP + 2 : ℤ) : ℝ) *
      Pr[ Base.Correctness_Adv(BasePKE,B(AdvCorr,RO.RO.asRO)).main () @ &mem : §res ] +
    (qV : ℝ) * gamma + 2 * ((qH + qP + 1 : ℤ) : ℝ) * Base.eps_msg := by
  -- EC: move: (pre_conclusion_cpa &m gamma_spread gs_ok A_count A_ll).
  -- EC: move: (correctness (AdvCorr(A)) &m qhc_small _ _).
  refine (pre_conclusion_cpa(cloneName, params, A, RA) mem gamma gs A_count A_ll).trans ?_
  exact add_le_add_left (add_le_add_left
    (add_le_add_right
      (AdvCorr_correctness(cloneName, params, A, RA) mem counts small A_count A_ll) _) _) _

end
end MLKEM.Security.Specification.FO_TT
