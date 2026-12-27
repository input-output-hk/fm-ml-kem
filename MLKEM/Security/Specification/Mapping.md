# EasyCrypt and Lean proof index

Each row links a named lemma or equivalence in the pinned Formosa source to its
Lean counterpart. The rows follow EasyCrypt order within each file. For a tour
of the games and the differences in the port, see the [proof guide](README.md#checked-results)
and [translation notes](README.md#differences-from-the-source).

To trace the IND-CCA bound, start at [Security768](#security768) or
[Security1024](#security1024). Both use [MLKEMSecurity](#mlkemsecurity).
Its reductions lead through [MLWE_PKE_Hash](#mlwe_pke_hash),
[FO_MLKEM](#fo_mlkem), [FO_UU](#fo_uu) and [FO_TT](#fo_tt).

The index covers the seven files below. It excludes clone obligations,
unnamed proof steps and supporting libraries. A matching name helps locate
a proof. Checking that the Lean statement captures the EasyCrypt statement
still requires reading both.

## FO_TT

| EasyCrypt | Lean |
| --- | --- |
| [`perm_eq_set`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L7) | [QueryLog.lean](FO_TT/QueryLog.lean#L12) |
| [`card_set`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L19) | [QueryLog.lean](FO_TT/QueryLog.lean#L22) |
| [`card_set_bnd`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L28) | [QueryLog.lean](FO_TT/QueryLog.lean#L29) |
| [`find_map`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L40) | [QueryLog.lean](FO_TT/QueryLog.lean#L34) |
| [`findP_Some`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L45) | [QueryLog.lean](FO_TT/QueryLog.lean#L57) |
| [`findP_None`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L57) | [QueryLog.lean](FO_TT/QueryLog.lean#L62) |
| [`corr_generalize`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L266) | [CorrectnessLog.lean](FO_TT/Correctness/CorrectnessLog.lean#L58) |
| [`Corr_Adv_queryA`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L326) | [QueryA.lean](FO_TT/Correctness/QueryA.lean#L56) |
| [`corr_movetopke_ro`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L403) | [LazyOracle.lean](FO_TT/Correctness/LazyOracle.lean#L31) |
| [`corr_movetob_ro`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L416) | [LazyOracle.lean](FO_TT/Correctness/LazyOracle.lean#L41) |
| [`corr_movetob`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L424) | [MoveToBase.lean](FO_TT/Correctness/MoveToBase.lean#L44) |
| [`CO1_lossless`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L492) | [FO_TT.lean](FO_TT/FO_TT.lean#L145) |
| [`Corr_Adv_queryB`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L494) | [QueryBound.lean](FO_TT/Correctness/QueryBound.lean#L17) |
| [`corr_preparepnp`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L632) | [Correctness.lean](FO_TT/Correctness/Correctness.lean#L60) |
| [`corr_pnp`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L744) | [Correctness.lean](FO_TT/Correctness/Correctness.lean#L127) |
| [`correctness`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L778) | [Correctness.lean](FO_TT/Correctness/Correctness.lean#L141) |
| [`OW_PCVA_G_PCO`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L986) | [Validity.lean](FO_TT/Validity/Validity.lean#L34) |
| [`PCO_PCO2`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1052) | [Validity.lean](FO_TT/Validity/Validity.lean#L78) |
| [`RO_get`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1212) | [CiphertextLog.lean](FO_TT/Validity/CiphertextLog.lean#L17) |
| [`RO_RO0_get`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1220) | [CiphertextLog.lean](FO_TT/Validity/CiphertextLog.lean#L28) |
| [`RO_H_get`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1228) | [CiphertextLog.lean](FO_TT/Validity/CiphertextLog.lean#L42) |
| [`G_PCO2_G0`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1237) | [CiphertextValidity.lean](FO_TT/Validity/CiphertextValidity.lean#L22) |
| [`G0_G1`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1265) | [CiphertextHybrid.lean](FO_TT/Validity/CiphertextHybrid.lean#L22) |
| [`HA_bad1`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1342) | [MatchBound.lean](FO_TT/Match/MatchBound.lean#L18) |
| [`G0_G1_1`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1388) | [MatchValidity.lean](FO_TT/Match/MatchValidity.lean#L24) |
| [`Orclb1_Orclb1'_Hget`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1435) | [SpreadOracle.lean](FO_TT/Match/SpreadOracle.lean#L19) |
| [`H_bad_Orclb1'`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1449) | [SpreadBound.lean](FO_TT/Match/SpreadBound.lean#L19) |
| [`ge0_gamma_spread`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1486) | [Spread.lean](FO_TT/Match/Spread.lean#L32) |
| [`H_bad_gamma_spread`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1499) | [SpreadHybrid.lean](FO_TT/Match/SpreadHybrid.lean#L37) |
| [`OW_PCVA_gamma`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1517) | [SpreadBound.lean](FO_TT/Match/SpreadBound.lean#L69) |
| [`G1_G2_RO`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1609) | [ReencryptGames.lean](FO_TT/Reencryption/ReencryptGames.lean#L76) |
| [`G1_G2_H`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1619) | [ReencryptGames.lean](FO_TT/Reencryption/ReencryptGames.lean#L86) |
| [`G1_G2`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1626) | [ReencryptBound.lean](FO_TT/Reencryption/ReencryptBound.lean#L41) |
| [`G2_corr_H`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1697) | [ReencryptLog.lean](FO_TT/Reencryption/ReencryptLog.lean#L46) |
| [`G2_correctness`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1709) | [ReencryptCorrectness.lean](FO_TT/Reencryption/ReencryptCorrectness.lean#L52) |
| [`G2_G3_H`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1770) | [ChallengeGame.lean](FO_TT/Recovery/ChallengeGame.lean#L36) |
| [`RO_in`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1781) | [ChallengeGame.lean](FO_TT/Recovery/ChallengeGame.lean#L28) |
| [`G2_G3`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1789) | [ChallengeBound.lean](FO_TT/Recovery/ChallengeBound.lean#L22) |
| [`G3_OW_CPA`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1812) | [ChallengeRecovery.lean](FO_TT/Recovery/ChallengeRecovery.lean#L21) |
| [`RO_count`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1833) | [ChallengeCount.lean](FO_TT/Recovery/ChallengeCount.lean#L11) |
| [`G3_Adv_queryA`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1840) | [ChallengeGuess.lean](FO_TT/Recovery/ChallengeGuess.lean#L93) |
| [`count0`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1871) | [ChallengeQuery.lean](FO_TT/Recovery/ChallengeQuery.lean#L51) |
| [`G3_OW_CPA_query`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1902) | [ChallengeQuery.lean](FO_TT/Recovery/ChallengeQuery.lean#L110) |
| [`corr_red_count`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1954) | [ReductionCount.lean](FO_TT/ReductionCount.lean#L25) |
| [`pre_conclusion`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L1979) | [PreConclusion.lean](FO_TT/PreConclusion.lean#L23) |
| [`conclusion`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L2005) | [Conclusion.lean](FO_TT/Conclusion.lean#L51) |
| [`G3_CPA_query`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L2064) | [ListBound.lean](FO_TT/Recovery/ListBound.lean#L28) |
| [`pre_conclusion_cpa`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L2127) | [Tight.lean](FO_TT/Tight.lean#L28) |
| [`conclusion_cpa`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L2162) | [Tight.lean](FO_TT/Tight.lean#L70) |

## FO_UU

In `CCAPre.lean`, the main proof follows the game hops directly. The two
estimates below it are checked separately by the [audit](Audit.lean#L67-L70).
Both [CCA proofs](FO_UU/CCAConclusion.lean) combine the correctness and recovery
estimates in [CCARecovery.lean](FO_UU/CCA/CCARecovery.lean). These shared
proofs apply the TT bounds to the same reductions as EasyCrypt.

| EasyCrypt | Lean |
| --- | --- |
| [`correctness_rel`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L122) | [UUCorrectness.lean](FO_UU/UUCorrectness.lean#L14) |
| [`correctness`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L146) | [UUCorrectness.lean](FO_UU/UUCorrectness.lean#L53) |
| [`Gm0_Gm1`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L682) | [RejectionBound.lean](FO_UU/Oracles/RejectionBound.lean#L80) |
| [`uu_goal_eager`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L741) | [EagerBound.lean](FO_UU/Oracles/EagerBound.lean#L69) |
| [`G1_G2`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L795) | [SimulationBound.lean](FO_UU/Simulation/SimulationBound.lean#L24) |
| [`bound_bad`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L942) | [FailureBound.lean](FO_UU/Simulation/FailureBound.lean#L24) |
| [`G2_G3`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L968) | [IndependentTransition.lean](FO_UU/IndependentKey/IndependentTransition.lean#L21) |
| [`bound_invert`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1047) | [InversionBound.lean](FO_UU/Inversion/InversionBound.lean#L55) |
| [`bound_bad2`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1151) | [InversionFailure.lean](FO_UU/Inversion/InversionFailure.lean#L56) |
| [`G3adv`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1177) | [IndependentBound.lean](FO_UU/IndependentKey/IndependentBound.lean#L55) |
| [`corr_goal_eagerC`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1236) | [CCAPre.lean](FO_UU/CCAPre.lean#L57) |
| [`corr_goal_eagerCI`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1256) | [CCAPre.lean](FO_UU/CCAPre.lean#L62) |
| [`owmod`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1276) | [OnlineBound.lean](FO_UU/Online/OnlineBound.lean#L25) |
| [`corr_goal_eagerOW`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1320) | [CCAPre.lean](FO_UU/CCAPre.lean#L69) |
| [`count_buuc`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1340) | [CCACorrectnessCount.lean](FO_UU/CCA/CCACorrectnessCount.lean#L50) |
| [`count_buuci`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1363) | [CCACorrectnessCount.lean](FO_UU/CCA/CCACorrectnessCount.lean#L38) |
| [`count_buuowmod`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1386) | [CCARecoveryCount.lean](FO_UU/CCA/CCARecoveryCount.lean#L59) |
| [`conclusion_cca_pre`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1415) | [CCAPre.lean](FO_UU/CCAPre.lean#L87) |
| [`conclusion`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1451) | [CCAConclusion.lean](FO_UU/CCAConclusion.lean#L40) |
| [`conclusion_cpa`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_UU.ec#L1516) | [CCAConclusion.lean](FO_UU/CCAConclusion.lean#L66) |

## FO_MLKEM

| EasyCrypt | Lean |
| --- | --- |
| [`go_parametric_corr_lro`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_MLKEM.ec#L148) | [FO_MLKEM.lean](FO_MLKEM/FO_MLKEM.lean#L105) |
| [`go_parametric_corr`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_MLKEM.ec#L174) | [ParametricCorrectness.lean](FO_MLKEM/ParametricCorrectness.lean#L22) |
| [`correctness_fo_k`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_MLKEM.ec#L203) | [PairedCorrectness.lean](FO_MLKEM/PairedCorrectness.lean#L120) |
| [`go_parametric_lro`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_MLKEM.ec#L346) | [ParametricCCA.lean](FO_MLKEM/ParametricCCA.lean#L54) |
| [`go_parametric`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_MLKEM.ec#L374) | [ParametricCCA.lean](FO_MLKEM/ParametricCCA.lean#L104) |
| [`same_scheme`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_MLKEM.ec#L422) | [SameScheme.lean](FO_MLKEM/SameScheme.lean#L33) |
| [`countB1x2`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_MLKEM.ec#L498) | [CombinedCount.lean](FO_MLKEM/CombinedCount.lean#L47) |
| [`conclusion_fo_mlkem`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_MLKEM.ec#L530) | [TransformSecurity.lean](FO_MLKEM/TransformSecurity.lean#L67) |

## MLWE_PKE_Hash

| EasyCrypt | Lean |
| --- | --- |
| [`cpa_proc`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L270) | [MLWECPAGenerators.lean](MLWE/CPA/MLWECPAGenerators.lean#L64) |
| [`corr_proc`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L336) | [MLWECorrectnessGenerators.lean](MLWE/Correctness/MLWECorrectnessGenerators.lean#L64) |
| [`hop1_left`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L411) | [MLWEFirstHop.lean](MLWE/CPA/MLWEFirstHop.lean#L94) |
| [`hop1_right`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L422) | [MLWEFirstHop.lean](MLWE/CPA/MLWEFirstHop.lean#L115) |
| [`hop2_left`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L478) | [MLWESecondHop.lean](MLWE/CPA/MLWESecondHop.lean#L21) |
| [`hop2_right`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L494) | [MLWESecondHop.lean](MLWE/CPA/MLWESecondHop.lean#L44) |
| [`game2_equiv`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L533) | [MLWEFinalGame.lean](MLWE/CPA/MLWEFinalGame.lean#L43) |
| [`game2_prob`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L547) | [MLWEFinalGame.lean](MLWE/CPA/MLWEFinalGame.lean#L62) |
| [`main_theorem`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L560) | [MLWECPA.lean](MLWE/CPA/MLWECPA.lean#L22) |
| [`matrix_props1`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L612) | [MLWENoise.lean](MLWE/Correctness/MLWENoise.lean#L27) |
| [`matrix_props2`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L617) | [MLWENoise.lean](MLWE/Correctness/MLWENoise.lean#L33) |
| [`noise_exp_val`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L623) | [MLWENoise.lean](MLWE/Correctness/MLWENoise.lean#L60) |
| [`correctness_noise`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L667) | [MLWEDecryption.lean](MLWE/Correctness/MLWEDecryption.lean#L42) |
| [`parts_work`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L736) | [MLWENoise.lean](MLWE/Correctness/MLWENoise.lean#L83) |
| [`correctness_split`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L802) | [MLWENoiseBound.lean](MLWE/Correctness/MLWENoiseBound.lean#L24) |
| [`correctness_bound_aux`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L824) | [MLWENoiseBound.lean](MLWE/Correctness/MLWENoiseBound.lean#L42) |
| [`cv_max`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L836) | [MLWENoiseBound.lean](MLWE/Correctness/MLWENoiseBound.lean#L50) |
| [`correctness_theorem`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L846) | [MLWECorrectness.lean](MLWE/Correctness/MLWECorrectness.lean#L24) |
| [`kg_same`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L871) | [MLWETransform.lean](MLWE/MLWETransform.lean#L43) |
| [`correctness`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L881) | [MLWEKEMCorrectness.lean](MLWE/Correctness/MLWEKEMCorrectness.lean#L48) |
| [`conclusion`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L928) | [MLWEConclusion.lean](MLWE/MLWEConclusion.lean#L58) |

## MLKEMSecurity

Where the names differ, the second column identifies the related Lean
definition or proof. For example, the Lean sampler calls `samplePolyCBD`
directly. The two EasyCrypt byte loops have no separate equivalence theorem
in this model. The generator and bridge rows use pure operations on fixed coins.

| EasyCrypt | Lean |
| --- | --- |
| [`kvec_le4`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L24) | [Distributions.lean](Instantiation/Distributions.lean#L14) |
| [`dv_vals`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L25) | [Distributions.lean](Instantiation/Distributions.lean#L18) |
| [`srand_ll`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L44) | [Distributions.lean](Instantiation/Distributions.lean#L46) |
| [`srand_fu`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L46) | [Distributions.lean](Instantiation/Distributions.lean#L47) |
| [`srand_uni`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L55) | [Distributions.lean](Instantiation/Distributions.lean#L48) |
| [`dRO_ll`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L70) | [Distributions.lean](Instantiation/Distributions.lean#L52) |
| [`dnbytes_ll`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L75) | [Distributions.lean](Instantiation/Distributions.lean#L56) |
| [`cbd_correct`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L162) | [`sampler_real` (vector sampler)](Instantiation/Generators/CBD2Sampler.lean#L22) |
| [`cbd_spec_eq`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L168) | [`samplePolyCBD` (shared sampler)](Experiments/Generators.lean#L66) |
| [`cbdspec_correct`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L182) | [`samplePolyCBD` (one implementation of the byte operation)](Experiments/Generators.lean#L66) |
| [`cbd2prfsem`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L201) | [`sampler_real` (vector sampler)](Instantiation/Generators/CBD2Sampler.lean#L22) |
| [`H_sem`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L286) | [`matrix_ntt` (matrix equality)](Instantiation/MLWEOperators.lean#L40) |
| [`prg_kg_sem`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L305) | [`prgKG` (pure generator)](Experiments/Challenges.lean#L68) |
| [`prg_enc_sem`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L343) | [`prgEnc` (pure generator)](Experiments/Challenges.lean#L72) |
| [`H_T_sem`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L388) | [`matrix_transpose_ntt` (matrix equality)](Instantiation/MLWEOperators.lean#L49) |
| [`kg_sampler_kg`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L470) | [MLWEOperators.lean](Instantiation/MLWEOperators.lean#L63) |
| [`enc_sampler_enc`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L523) | [MLWEOperators.lean](Instantiation/MLWEOperators.lean#L69) |
| [`dec_sampler_dec`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L579) | [MLWEOperators.lean](Instantiation/MLWEOperators.lean#L24) |
| [`kg_bridge`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L699) | [`keygen_eq` (on fixed coins)](Instantiation/MLWEOperators.lean#L78) |
| [`enc_bridge`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L702) | [`enc_eq` (on fixed coins)](Instantiation/MLWEOperators.lean#L87) |
| [`dec_bridge`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L709) | [`dec_eq` (on fixed coins)](Instantiation/MLWEOperators.lean#L91) |
| [`encode12_toipolyvecK`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L742) | [`roundtrip` (codec identity)](../../Equivalence/Libcrux/Codecs/Keys/Roundtrip.lean#L61) |
| [`pk_encodeK`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L750) | [MLWEOperators.lean](Instantiation/MLWEOperators.lean#L14) |
| [`sk_encodeK`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L753) | [MLWEOperators.lean](Instantiation/MLWEOperators.lean#L18) |
| [`check_ek_encode`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L757) | [MLWEOperators.lean](Instantiation/MLWEOperators.lean#L21) |
| [`keygen_eq`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L956) | [MLWEOperators.lean](Instantiation/MLWEOperators.lean#L78) |
| [`enc_eq`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L989) | [MLWEOperators.lean](Instantiation/MLWEOperators.lean#L87) |
| [`dec_eq`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L1009) | [MLWEOperators.lean](Instantiation/MLWEOperators.lean#L91) |
| [`dvector_poly2alg`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L1129) | [MLWEProductLaws.lean](Instantiation/MLWEProductLaws.lean#L20) |
| [`kg_prg_bound`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L1161) | [MLKEMGeneratorBounds.lean](Instantiation/Generators/MLKEMGeneratorBounds.lean#L210) |
| [`enc_prg_bound`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L1362) | [MLKEMGeneratorBounds.lean](Instantiation/Generators/MLKEMGeneratorBounds.lean#L218) |
| [`mlkem_spec_security_pre`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L1538) | [MLKEMSecurityPre.lean](MLKEMSecurityPre.lean#L85) |
| [`mlkem_spec_correctness_pre`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L1674) | [MLKEMCorrectness.lean](MLKEMCorrectness.lean#L71) |
| [`mlkem_spec_security`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L1710) | [MLKEMSecurity.lean](MLKEMSecurity.lean#L21) |
| [`mlkem_spec_correctness`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec#L1862) | [MLKEMCorrectness.lean](MLKEMCorrectness.lean#L90) |

## Security768

| EasyCrypt | Lean |
| --- | --- |
| [`mlkem768_secure`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/Security768.ec#L54) | [Security768.lean](Security768.lean#L14) |

## Security1024

| EasyCrypt | Lean |
| --- | --- |
| [`mlkem1024_secure`](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/Security1024.ec#L54) | [Security1024.lean](Security1024.lean#L14) |
