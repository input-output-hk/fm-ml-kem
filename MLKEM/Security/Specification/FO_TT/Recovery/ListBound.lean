import MLKEM.Security.Specification.FO_TT.Recovery.ListRecovery
import MLKEM.Security.Specification.FO_TT.Recovery.ListState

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

theorem BasePKE_glob : (FVP.fvP BasePKE).glob = ⊥ := by
  have hf : (FVP.fvP BasePKE).FinitelySupported :=
    Footprint.FinitelySupported.mono fvP_BasePKE (by fp_finite)
  have h := Footprint.le_compl_glob_symm (G := ⊥ᶜ) hf (fvP_BasePKE.trans bot_le)
  have hb := (Footprint.le_compl_comm _ _).mp h
  rw [Footprint.compl_compl] at hb
  exact le_antisymm hb bot_le

section
declare module A <: PKEROM.PCVA_ADV {-RO.RO.m, -RO.FRO.m, -PKEROM.OW_PCVA.sk, -PKEROM.OW_PCVA.cc,
  -CountO.c_h, -CountO.c_cvo, -CountO.c_pco, -Gm.m, -Gm.r, -Gm.log, -Gm.bad_corr,
  -Hybrid0.Count.c, -Hybrid0.HybOrcl.l, -Hybrid0.HybOrcl.l0, -O_AdvOW.pk,
  -Base.OW_CPA.pk, -Base.OW_CPA.sk, -Base.OW_CPA.m, -Base.OW_CPA.m', -Base.OW_CPA.cc, -Orclb1.bad, -H_bad_.c,
  -Base.OWL_CPA.pk, -Base.OWL_CPA.sk, -Base.OWL_CPA.m, -Base.OWL_CPA.cc, -Base.OWL_CPA.l,
  -Base.OWvsIND.Bowl.m0, -Base.OWvsIND.Bowl.m1, -Base.OWvsIND.Bowl.pk, -Base.OWvsIND.Bowl.l,
  -Base.BOWp.m''} with glob RA

variable [Countable ciphertext]

-- Discharge the cloned list game's disjointness conditions.
/-- FO_TT.ec 2064–2125. Reduce the logged challenge to CPA with the
entire list, paying for the list length only in the guessing term. -/
theorem G3_CPA_query (mem : VariableAssignment)
    (A_count : ∀ (O <: Hash {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      ∀ (V <: PKEROM.VA_ORC {-CountO.c_h,-CountO.c_cvo,-CountO.c_pco,-RA}),
      hoare[ A(CountH(O),CountO(V)).find :
        §CountO.c_h = 0 ∧ §CountO.c_cvo = 0 ∧ §CountO.c_pco = 0 ==>
        §CountO.c_h ≤ qH ∧ §CountO.c_cvo ≤ qV ∧ §CountO.c_pco ≤ qP ])
    (A_ll : ∀ (O <: Hash {-RA}), ∀ (V <: PKEROM.VA_ORC {-RA}), islossless V.cvo →
      islossless V.pco → islossless O.get → islossless A(O,V).find) :
    Pr[ G3(A).main () @ &mem :
      dec (§PKEROM.OW_PCVA.sk).2 §PKEROM.OW_PCVA.cc = some §Gm.m ∧
      FMap.dom §RO.RO.m §Gm.m ] ≤
    2 * (((qH + qP : ℤ) : ℝ) * Base.eps_msg +
      |Pr[ Base.CPA(BasePKE,Base.OWvsIND.Bowl(AdvOWL_query(A))).main () @ &mem : §res ] - 1/2|) := by
  -- EC: case (qH = 0 /\ qP = 0).
  rcases (add_nonneg ge0_qH ge0_qP).eq_or_lt with hz | hn
  · rw [G3_query_zero mem hz.symm A_count, ← hz, Int.cast_zero, zero_mul, zero_add]
    positivity
  -- EC: have := OWvsIND.ow_ind_l BasePKE (AdvOWL_query(A)) &m (qH + qP) _ _ _ _ _ _.
  refine (G3_list mem hn).trans ?_
  exact @Base.OWvsIND.ow_ind_l _ _ _ _ _ _ _ _ _ _ _ _ cloneName params
    BasePKE ⟨by fp_finite,by fp_disjoint⟩ (AdvOWL_query(A))
      ⟨by fp_finite, by
        rw [BasePKE_glob, bot_sup_eq]
        exact (FVP.fvP_app AdvOWL_query A).trans
          (sup_le (fvP_AdvOWL_query.trans (by fp_disjoint)) (by fp_disjoint))⟩
    mem (qH + qP) hn.le (by simpa only [BasePKE, Base.Scheme.kg.mk_simp] using BasePKE_kg_ll)
    (by simpa only [BasePKE, Base.Scheme.enc.mk_simp] using BasePKE_enc_ll)
    (by simpa only [BasePKE, Base.Scheme.dec.mk_simp] using BasePKE_dec_ll)
    (AdvOWL_ll hn A_ll) (AdvOWL_size A_count)

end
end MLKEM.Security.Specification.FO_TT
