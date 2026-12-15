import Lean.Util.CollectAxioms
import MLKEM.Security.Specification.FO_TT.Correctness.GuessLog
import MLKEM.Security.Specification.FO_TT.Correctness.Correctness
import MLKEM.Security.Specification.FO_TT.Validity.Validity
import MLKEM.Security.Specification.FO_TT.Match.SpreadBound
import MLKEM.Security.Specification.FO_TT.Reencryption.ReencryptBound
import MLKEM.Security.Specification.FO_TT.BeforeGuess
import MLKEM.Security.Specification.FO_UU.UUCorrectness
import MLKEM.Security.Specification.FO_UU.Simulation.SimulationBound
import MLKEM.Security.Specification.FO_UU.Simulation.FailureBound
import MLKEM.Security.Specification.FO_UU.CCAConclusion
import MLKEM.Security.Specification.FO_MLKEM.TransformSecurity
import MLKEM.Security.Specification.Instantiation.Distributions
import MLKEM.Security.Specification.MLWE.MLWEConclusion
import MLKEM.Security.Specification.MLKEMSecurity
import MLKEM.Security.Specification.Security768
import MLKEM.Security.Specification.Security1024
import MLKEM.Security.Specification.Probe

/-! Reject any additional axioms in the security reductions. In particular,
these proofs are independent of the extracted Rust hash interfaces. -/

namespace MLKEM.Security.Specification

run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for proof in #[``LorR.pr_AdvLR_AdvRndLR, ``KEM.pr_CPA_LR, ``PKE.pr_CPA_LR, ``PKE.ow_perfect,
      ``PKE.OWvsIND.ow_ind_l, ``PKE.OWvsIND.ow_ind, ``kvec_le4, ``dv_vals,
      ``eta_vals768, ``eta_vals1024, ``eta_vals512_fails,
      ``PKE_ROM.pr_CPA_LR, ``PlugAndPray.PBound, ``PlugAndPray.PBound_mult,
      ``Means.prCond, ``Means.Mean, ``Means.Mean_uni,
      ``Hybrid.WLR_shift, ``Hybrid.WL0_GLA, ``Hybrid.WRq_GRA, ``Hybrid.Hybrid0,
      ``Hybrid.game_mean, ``Hybrid.Hybrid_restr,
      ``FO_TT.perm_eq_set, ``FO_TT.card_set_bnd, ``FO_TT.find_map,
      ``FO_TT.findP_Some, ``FO_TT.findP_None, ``FO_TT.CO1_lossless,
      ``FO_TT.corr_oracle, ``FO_TT.corr_generalize,
      ``FO_TT.corr_movetopke_ro, ``FO_TT.corr_movetob_ro, ``FO_TT.Corr_Adv_queryA,
      ``FO_TT.corr_movetob, ``FO_TT.Corr_Adv_queryB, ``FO_TT.last_query,
      ``FO_TT.corr_preparepnp, ``FO_TT.corr_pnp, ``FO_TT.correctness,
      ``FO_TT.OW_PCVA_G_PCO, ``FO_TT.PCO_PCO2, ``FO_TT.OW_PCVA_G_PCO2,
      ``FO_TT.RO_get, ``FO_TT.RO_RO0_get, ``FO_TT.RO_H_get, ``FO_TT.G_PCO2_G0,
      ``FO_TT.G0_calls, ``FO_TT.G0_G1, ``FO_TT.OW_PCVA_G1,
      ``FO_TT.D_lazy, ``FO_TT.HA_bad1, ``FO_TT.hyb_bad, ``FO_TT.G0_G1_1, ``FO_TT.OW_PCVA_bad,
      ``FO_TT.ge0_gamma_spread, ``FO_TT.HA_gamma, ``FO_TT.H_bad_gamma_spread,
      ``FO_TT.H_bad_Orclb1', ``FO_TT.OW_PCVA_gamma,
      ``FO_TT.G1_G2_RO, ``FO_TT.G1_G2_H, ``FO_TT.G1_G2, ``FO_TT.G2_corr_H,
      ``FO_TT.G2_corr_call, ``FO_TT.G2_correctness, ``FO_TT.G2_G3_H, ``FO_TT.RO_in,
      ``FO_TT.G2_G3, ``FO_TT.G3_OW_CPA, ``FO_TT.OW_PCVA_before_guess,
      ``FO_TT.RO_count, ``FO_TT.G3_count,
      ``FO_TT.G3_guess, ``FO_TT.G3_Adv_queryA, ``FO_TT.count0, ``FO_TT.G3_query_zero,
      ``FO_TT.G3_query_guess, ``FO_TT.G3_OW_CPA_query, ``FO_TT.pre_conclusion,
      ``FO_TT.corr_red_count, ``FO_TT.AdvCorr_count, ``FO_TT.AdvCorr_correctness, ``FO_TT.conclusion,
      ``FO_TT.AdvOWL_size, ``FO_TT.G3_list, ``FO_TT.G3_CPA_query,
      ``FO_TT.pre_conclusion_cpa, ``FO_TT.conclusion_cpa,
      ``FO_UU.correctness_rel, ``FO_UU.correctness,
      ``PRFGames.RF_f_ll, ``PRFGames.PRF_init_ll,
      ``FO_UU.Gm1_RF, ``FO_UU.Gm0_PRF, ``FO_UU.Gm0_Gm1,
      ``FO_UU.RO_LFinRO_init, ``FO_UU.GFinRO_RO_init, ``FO_UU.GFinRO_RO_get,
      ``FO_UU.RO_LFinRO_D, ``FO_UU.FinRO_FunRO_D, ``FO_UU.pr_RO_FunRO_D,
      ``FO_UU.Gm1_real, ``FO_UU.Gm1_eager, ``FO_UU.uu_goal_eager,
      ``FO_UU.consistent_empty, ``FO_UU.consistent_accept, ``FO_UU.consistent_reject,
      ``FO_UU.consistent_query, ``FO_UU.Gm1_main2, ``FO_UU.G1_G2_get, ``FO_UU.G1_G2_dec,
      ``FO_UU.G1_G2_guess, ``FO_UU.G1_G2,
      ``FO_UU.failed_step, ``FO_UU.failure_guess, ``FO_UU.bound_bad,
      ``FO_UU.G3adv_eq, ``FO_UU.G3adv_half, ``FO_UU.G3adv,
      ``FO_UU.G2_G3_get, ``FO_UU.G2_G3_failure, ``FO_UU.G2_G3_guess, ``FO_UU.G2_G3,
      ``FO_UU.cca_to_inversion,
      ``FO_UU.seen_update, ``FO_UU.seen_unique, ``FO_UU.invert_ow_guess, ``FO_UU.invert_ow,
      ``FO_UU.invert_get, ``FO_UU.invert_guess, ``FO_UU.invert_event, ``FO_UU.bound_invert,
      ``FO_UU.bound_bad2, ``FO_UU.cca_to_eager_ow,
      ``FO_UU.counted_step, ``FO_UU.counted_unique, ``FO_UU.owmod_guess, ``FO_UU.owmod,
      ``FO_UU.corr_goal_eager, ``FO_UU.ow_goal_eager, ``FO_UU.corr_goal_eagerC,
      ``FO_UU.corr_goal_eagerCI, ``FO_UU.corr_goal_eagerOW, ``FO_UU.conclusion_cca_pre,
      ``FO_UU.count_once, ``FO_UU.count_corr_adv, ``FO_UU.count_buuc, ``FO_UU.count_buuci,
      ``FO_UU.count_ow_adv, ``FO_UU.count_buuowmod,
      ``FO_UU.BUUC_ll, ``FO_UU.BUUCI_ll, ``FO_UU.BUUOWMod_ll,
      ``FO_UU.oracle_copy, ``FO_UU.lazy_copy, ``FO_UU.corr_copy, ``FO_UU.ow_copy,
      ``FO_UU.correctness_buuc, ``FO_UU.correctness_buuci, ``FO_UU.cca_to_base_correctness,
      ``FO_UU.recovery_to_base, ``FO_UU.recovery_buuowmod,
      ``FO_UU.conclusion, ``FO_UU.conclusion_cpa,
      ``FO_UU.go_parametric_corr_lro, ``FO_UU.go_parametric_corr,
      ``FO_UU.linked_step, ``FO_UU.pair_enc, ``FO_UU.pair_dec,
      ``FO_UU.paired_correctness, ``FO_UU.correctness_fo_k,
      ``FO_UU.go_parametric_lro, ``FO_UU.go_parametric, ``FO_UU.paired_get,
      ``FO_UU.same_scheme, ``FO_UU.countB1x2, ``FO_UU.B1x2_ll,
      ``FO_UU.conclusion_fo_mlkem,
      ``MLWE.dvector_ll, ``MLWE.dvector1E, ``MLWE.duni_ll, ``MLWE.dshort_ll,
      ``MLWE.duni_fu, ``MLWE.duni_uni, ``MLWE.duni_funi, ``MLWE.duni_matrix_ll,
      ``MLWE.duni_matrix_fu, ``MLWE.duni_matrix_uni, ``MLWE.duni_matrix_funi,
      ``MLWE_PKE_Hash.prg_kg_ideal_ll, ``MLWE_PKE_Hash.prg_enc_ideal_ll,
      ``MLWE_PKE_Hash.cpa_proc, ``MLWE_PKE_Hash.corr_proc,
      ``MLWE_PKE_Hash.hop1_left, ``MLWE_PKE_Hash.hop1_right,
      ``MLWE_PKE_Hash.hop2_left, ``MLWE_PKE_Hash.hop2_right,
      ``MLWE_PKE_Hash.game2_equiv, ``MLWE_PKE_Hash.game2_prob, ``MLWE_PKE_Hash.main_theorem,
      ``MLWE_PKE_Hash.noise_exp_val, ``MLWE_PKE_Hash.parts_work,
      ``MLWE_PKE_Hash.correctness_noise, ``MLWE_PKE_Hash.correctness_split,
      ``MLWE_PKE_Hash.correctness_bound_aux, ``MLWE_PKE_Hash.cv_max,
      ``MLWE_PKE_Hash.correctness_theorem, ``MLWE_PKE_Hash.kg_same,
      ``MLWE_PKE_Hash.cpa_same, ``MLWE_PKE_Hash.corr_same, ``MLWE_PKE_Hash.correctness,
      ``MLWE_PKE_Hash.cpa_bound, ``MLWE_PKE_Hash.corr_bound, ``MLWE_PKE_Hash.conclusion,
      ``Rq.nttK, ``Rq.invnttK, ``Rq.eval_mul, ``Rq.mul_comm_ntt, ``Rq.add_comm_ntt, ``Rq.sub_comm_ntt,
      ``Rq.nttvK, ``Rq.invnttvK, ``Rq.comm_nttv_add, ``Rq.comm_ntt_dotp, ``Rq.comm_nttv_mmul,
      ``Rq.poly2polyrK, ``Rq.polyr2polyK, ``Rq.mul_lift, ``Rq.add_lift, ``Rq.sub_lift,
      ``Rq.poly2algK, ``Rq.alg2polyK, ``Rq.poly2almat_trmx, ``Rq.poly2alg_dot, ``Rq.poly2alg_mmul,
      ``Codec.decode_encode, ``Codec.encode_decode,
      ``Formosa.keygen_eq, ``Formosa.enc_eq, ``Formosa.dec_eq,
      ``Formosa.duni_R_ll, ``Formosa.duni_R_fu, ``Formosa.duni_R_uni,
      ``Formosa.dshort_R_ll, ``Formosa.transform_eq, ``Formosa.algebraic_cca,
      ``Formosa.good_message, ``Formosa.rounding, ``Formosa.decodeV_encodeV,
      ``Formosa.decodeU_encodeU, ``Formosa.noise_commutes, ``Formosa.cv_bound_valid,
      ``Formosa.encode_noise, ``Formosa.good_decode, ``Formosa.failure_eq,
      ``Formosa.challenge1_eq, ``Formosa.challenge2_eq, ``Formosa.fo_cca,
      ``Formosa.cca_eq,
      ``Formosa.sampler_real, ``Formosa.sampler_ideal, ``Formosa.independent_eq,
      ``Formosa.sampler_rf, ``Formosa.last_rf, ``Formosa.kg_prg_bound,
      ``Formosa.enc_prg_bound, ``Formosa.trial_bounds,
      ``Formosa.fresh_slots, ``Formosa.packed_mid, ``Formosa.kg_law,
      ``Formosa.cpa_hybrids, ``Formosa.corr_hybrids,
      ``Formosa.mlkem_spec_security_pre, ``Formosa.mlkem_spec_security,
      ``Formosa.mlkem768_secure, ``Formosa.mlkem1024_secure,
      ``Models.Gaudi.FIPS202.keccak, ``Models.Gaudi.FIPS202.keccakF_injective,
      ``Models.Gaudi.FIPS202.padding, ``Concrete.shakeFacts,
      ``Concrete.kyber_terminates, ``Concrete.matrixTotal,
      ``Concrete.mlkem768_secure, ``Concrete.mlkem1024_secure,
      ``Security768.mlkem768_secure, ``Security768.compact,
      ``Security1024.mlkem1024_secure, ``Security1024.compact,
      ``Sampling.kyber_terminates, ``Sampling.matrixTotal,
      ``Formosa.Split.premises_iff, ``Formosa.Split.cpa_iff,
      ``Formosa.Split.corr_iff, ``Formosa.correctness_eq,
      ``Formosa.mlkem_spec_correctness_pre, ``Formosa.mlkem_spec_correctness,
      ``Concrete.mlkem768_correctness, ``Concrete.mlkem1024_correctness,
      ``Formosa.Secure, ``Formosa.probe_instance,
      ``Formosa.stateful_probe_instance, ``Formosa.premises_exist,
      ``FO_UU.row_ll, ``FO_UU.rind_choose_ll,
      ``FO_UU.rowl_choose_ll, ``FO_UU.corr_find_ll,
      ``FO_TT.guess_log, ``FO_TT.corr_guess_bound,
      ``FO_TT.BasePKE_kg_ll, ``FO_TT.BasePKE_enc_ll, ``FO_TT.BasePKE_dec_ll,
      ``srand_point, ``dRO_ll, ``dnbytes_ll, ``seed_list_bound] do
    for ax in ← Lean.collectAxioms proof do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {proof}"

end MLKEM.Security.Specification
