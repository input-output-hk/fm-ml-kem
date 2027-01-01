# Porting Formosa's security proof

The target is the IND-CCA bound in
[MLKEMSecurity.ec](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/MLKEMSecurity.ec)
for ML-KEM-768 and ML-KEM-1024. The existing
[algorithmic equivalences](../../Equivalence/Complete.lean) cover all three variants
and are separate from this security argument.

Lean proves the [source statements](Statements.lean) in
[MLKEMSecurity.lean](MLKEMSecurity.lean). The default build audits both
proofs and the [transfer to Rust](../Libcrux/README.md). See the
[contract](../Libcrux/README.md#source-contract) for the inequality
and the [hash model](PLAN.md#hash-agreement-and-the-security-model).

The [boilerplate map](../../../BOILERPLATE.md#how-to-read-the-shared-premises)
lists the shared query and losslessness premises. `tt_variables` and
`uu_variables` resume the section parameters of the corresponding
EasyCrypt theory. Each theorem retains its original argument order.

## Proof directories

For the parameter-specific claims, start with the [side-by-side statements](#reviewing-the-statements-side-by-side).
The [proof index](Mapping.md) links individual EasyCrypt declarations to their Lean counterparts
in source order. The tables here follow the reductions from the underlying games to ML-KEM.

| Directory | Role in the proof | Where to start |
| --- | --- | --- |
| [Experiments](Experiments/) | ML-KEM games, reduction adversaries and generator trials | [Bound](Statements.lean) and [example adversaries](Probe.lean) |
| [Games](Games/) and [Probability](Probability/) | PKE and KEM games, one-way security, guessing and hybrid arguments | [Base games](#base-games-and-probability) |
| [FO_TT](FO_TT/) | Re-encryption, correctness, validity and message recovery | [Reduction steps](#fo_tt) and [Tight.lean](FO_TT/Tight.lean) |
| [FO_UU](FO_UU/) | Two-oracle CCA reduction, including simulated decapsulation and inversion | [Reduction steps](#fo_uu) and [CCAConclusion.lean](FO_UU/CCAConclusion.lean) |
| [FO_MLKEM](FO_MLKEM/) | Relating the two-oracle proof to ML-KEM's single oracle | [TransformSecurity.lean](FO_MLKEM/TransformSecurity.lean) |
| [MLWE](MLWE/) | Generic CPA and correctness bounds for hashed MLWE | [MLWEConclusion.lean](MLWE/MLWEConclusion.lean) |
| [Algebra](Algebra/) and [Instantiation](Instantiation/) | Ring operations, NTT, codecs, sampling and generator bounds for ML-KEM | [Concrete results](#ml-kem-instantiation) and [MLKEMSecurity.lean](MLKEMSecurity.lean) |

The reductions use Gaudí's tactics directly. [GameTactics](Gaudi/GameTactics.lean)
contains two lemmas for sampling and swapping global writes.
The [Rust transfer](../Libcrux/README.md) applies the source
theorems to the portable implementation.

## Reviewing the statements side by side

For the portable implementation, see the [Rust probability statements](../Libcrux/README.md#review-the-implementation-bound).
The table below compares the specification games.

| EasyCrypt | Expanded Gaudi theorem | IND-CCA inequality |
| --- | --- | --- |
| [Security768.ec](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/Security768.ec#L20-L148) | [mlkem768_secure](Security768.lean#L14) | [Lines 108–122](Security768.lean#L108-L122) |
| [Security1024.ec](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/Security1024.ec#L20-L148) | [mlkem1024_secure](Security1024.lean#L14) | [Lines 108–122](Security1024.lean#L108-L122) |

The `EC` comments give the source line ranges. Each theorem uses the
concrete FIPS 202 instance and the specification game. [SecurityContext.lean](SecurityContext.lean)
groups the shared adversary state restrictions. The binder `with_adversary state`
makes those restrictions available to all seven reductions. In the query bound,
`{-counter,-RA}` excludes the hash counter and the adversary's private state
from both oracles. Each `k1`–`k7` pair and `e1`–`e7` inequality appears
in EasyCrypt order. The expanded theorems use separate `DC_KG`, `DC_ENC`, `D_KG` and `D_ENC`
experiments. [Key generation](Instantiation/Premises/SplitKeygen.lean) and [encryption](Instantiation/Premises/SplitEncryption.lean)
prove the real and ideal probabilities equal to those of the merged trials.
[Split.premises_iff](Instantiation/Premises/SplitPremises.lean) proves both directions for all
21 bounds. The numerical bounds themselves remain assumptions.

Each file derives the expanded theorem from the shared proof, then uses
it to recover `Secure source` in `compact`, proving the six query equalities.
The [specification audit](Audit.lean) checks both directions. Lean
checks the two Lean formulations. Comparing the transcription with EasyCrypt
still requires review.

### Statement review for 768 and 1024

The review compares the two expanded statements above with Formosa at
[`519f154`](https://github.com/formosa-crypto/formosa-libjade/tree/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties).
Each variant has 54 probability expressions in the same order. The comparison
identifies the corresponding module names, the local coin slots and the
specification CCA game. It covers the following parts of the bound.

| EasyCrypt lines | Correspondence and differences in Lean |
| --- | --- |
| 20–34 | [AdversaryState](FO_MLKEM/TransformSecurity.lean#L36-L41) names a finite region `RA` containing the adversary's globals. The [adapter](FO_MLKEM/TransformSecurity.lean#L29-L32), [UU and TT](FO_UU/CCA/Restrictions.lean) and [private game state](Statements.lean#L75-L79) exclude their own variables from that region. Lean explicitly excludes temporary counters and hybrid variables. Some EasyCrypt module globals become procedure locals or fresh slots. |
| 36–52 | [Applies](Experiments/Reductions.lean#L30-L51) constructs all seven reductions and the rejection distinguisher from the same adversary. The five correctness trials precede the two CPA trials. `ROWq` still has premises even though its gap drops out of the conclusion. |
| 54–112 | One failure probability and 21 differences of probabilities give 43 expressions. The seven key-generation PRG bounds use `hsadv`. Seven key-generation and seven encryption PRF bounds use `prfadv`. All 22 inequalities are hypotheses. |
| 113–127 | [Parameters](Statements.lean#L15-L51) use a natural `qHK` for Formosa's [nonnegative integer](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_MLKEM.ec#L54). Both versions require `2qHK + 2 < 2²⁵⁶ − 1`. The Hoare triple bounds hash calls from a zero counter. Losslessness requires terminating oracles. Setting the unused `qD` to zero imposes no decapsulation limit. |
| 128–147 | The remaining 11 expressions are the CCA win probability, four pairs of hashed-MLWE probabilities and the real and random rejection probabilities. The [bound](Statements.lean#L67-L73) keeps both factors of two, the failure multiplier `3(2qHK + 3) + 1`, the absolute rejection gap and the entropy term `2(2qHK + 2)·2⁻²⁵⁶`. |

The two languages model module state differently. The comparison does not
establish a translation of arbitrary EasyCrypt adversaries into Gaudi.
Within Lean, the [Rust transfer](../Libcrux/RustSecurity.lean#L30-L48)
preserves the CCA probability for the same adversary and initial memory.
The [implementation statements](../Libcrux/README.md#review-the-implementation-bound)
retain the random oracle and the numerical assumptions. This review covers
the two parameter-specific statements.

## Checked results

The statements below live in `MLKEM.Security.Specification`. The source paths refer to
[Formosa's ML-KEM proofs at 519f154](https://github.com/formosa-crypto/formosa-libjade/tree/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem).
Use `lake build` for the whole project or `lake build MLKEM.Security.Specification.Audit`
and `lake env leanchecker -v MLKEM.Security.Specification` for the reductions. The
[audit](Audit.lean) rejects axioms outside `propext`, `Quot.sound` and
`Classical.choice` in the listed theorems.

### Base games and probability

| EasyCrypt | Lean | Result |
| --- | --- | --- |
| Library `LorR.eca`, unit input | [LorR](Games/LorR.lean) | Difference in acceptance probabilities equals twice the randomized game's advantage. |
| `security/PKE_ROM.ec`, theory `PKE` | [PKE_ROM](Games/PKE_ROM.lean) | Games, `pr_CPA_LR`, `eps_msgE` and `OWvsIND.boundl`. |
| Same theory | [OWvsIND](Games/OWvsIND.lean) | `ow_perfect` bounds the effect of testing by decryption. `OWvsIND.ow_ind_l` reduces list recovery to CPA. |
| Same theory | [OneWay](Games/OneWay.lean) | `OWvsIND.ow_ind` reduces single-message recovery to CPA plus a correctness error. |
| `security/KEM_ROM.ec`, theory `KEM` | [KEM](Games/KEM.lean) | Correctness, CPA and CCA games and the real-versus-random identity `pr_CPA_LR`. |
| `security/KEM_ROM.ec`, theories `KEM_ROM` and `KEM_ROM_x2` | [KEM_ROM](Games/KEM_ROM.lean) | Correctness and CCA games with one or two oracles. |
| `security/PKE_ROM.ec`, theory `PKE_ROM` | [PKEOracle](Games/PKEOracle.lean) | The CPA identity with shared oracle state, correctness game and validity-oracle games. |
| Library `PlugAndPray.eca` | [PlugAndPray](Probability/PlugAndPray.lean) | `PBound` and `PBound_mult` for an arbitrary stateful game and a nonempty index list, allowing duplicates. |
| Library `Means` | [Means](Probability/Means.lean) | `prCond`, `introOrs`, `Mean` and `Mean_uni` express the game on a random input as a weighted sum of fixed-input games. |
| Library `encryption/Hybrid.ec` | [Hybrid](Probability/Hybrid.lean), [HybridShift](Probability/HybridShift.lean), [HybridRight](Probability/HybridRight.lean), [HybridBound](Probability/HybridBound.lean) | `Hybrid_restr` proves the exact bounded-query identity, including zero queries. |

### FO_TT

| EasyCrypt | Lean | Result |
| --- | --- | --- |
| `security/FO_TT.ec`, lines 7–257 and 492 | [QueryLog](FO_TT/QueryLog.lean), [FO_TT](FO_TT/FO_TT.lean) | Map lemmas, base scheme, re-encryption transform, correctness adversaries and `CO1_lossless`. |
| Same theory, lines 264–314 | [CorrectnessLog](FO_TT/Correctness/CorrectnessLog.lean) | `corr_generalize` bounds the transformed scheme's failure probability by that of a base failure on a logged message. |
| Same theory, index clone and guessing step of `corr_pnp` | [GuessLog](FO_TT/Correctness/GuessLog.lean) | `corr_guess_bound` combines the failure bound with a uniform guess among `qHC + 1` positions. |
| Same theory, lines 326–490 | [QueryA](FO_TT/Correctness/QueryA.lean), [LazyOracle](FO_TT/Correctness/LazyOracle.lean), [MoveToBase](FO_TT/Correctness/MoveToBase.lean) | `Corr_Adv_queryA`, both eager-to-lazy equalities and `corr_movetob` relate adversary B to the base correctness game. |
| Same theory, lines 494–631 | [EagerInvariant](FO_TT/Correctness/EagerInvariant.lean), [QueryB](FO_TT/Correctness/QueryB.lean), [QueryBound](FO_TT/Correctness/QueryBound.lean) | `Corr_Adv_queryB` proves agreement through the guessed query and preserves both length bounds. |
| Same theory, lines 632–802 | [LastQuery](FO_TT/Correctness/LastQuery.lean), [Correctness](FO_TT/Correctness/Correctness.lean) | `corr_preparepnp`, `corr_pnp` and `correctness` complete the generic TT correctness reduction. |
| Same theory, lines 805–1085 | [ValidityGames](FO_TT/Validity/ValidityGames.lean), [Validity](FO_TT/Validity/Validity.lean) | `OW_PCVA_G_PCO` and `PCO_PCO2` bound message recovery with validity oracles by the game where each plaintext check populates the random oracle. |
| Same theory, lines 1087–1264 | [CiphertextGames](FO_TT/Validity/CiphertextGames.lean), [CiphertextLog](FO_TT/Validity/CiphertextLog.lean), [CiphertextValidity](FO_TT/Validity/CiphertextValidity.lean) | `G_PCO2_G0` preserves success when moving to the logged hybrid game. |
| Same theory, lines 1265–1306 | [CiphertextCount](FO_TT/Validity/CiphertextCount.lean), [CiphertextHybrid](FO_TT/Validity/CiphertextHybrid.lean) | `G0_calls` bounds hybrid calls by the number of validity queries. `G0_G1` gives the exact difference. `OW_PCVA_G1` composes it with the preceding one-wayness bound. |
| Same theory, lines 1307–1408 | [MatchGames](FO_TT/Match/MatchGames.lean), [MatchBound](FO_TT/Match/MatchBound.lean), [MatchHybrid](FO_TT/Match/MatchHybrid.lean), [MatchValidity](FO_TT/Match/MatchValidity.lean) | `HA_bad1` replaces the game difference by the probability of a match at the selected query. `G0_G1_1` and `OW_PCVA_bad` apply the result to the logged game. |
| Same theory, lines 1410–1536 | [Spread](FO_TT/Match/Spread.lean), [SpreadHybrid](FO_TT/Match/SpreadHybrid.lean), [SpreadOracle](FO_TT/Match/SpreadOracle.lean), [SpreadBound](FO_TT/Match/SpreadBound.lean) | `H_bad_Orclb1'` couples the selected query to fresh coins. `H_bad_gamma_spread` applies the failure event lemma. `OW_PCVA_gamma` bounds one-wayness by the rejecting game plus qV times the spread bound. |
| Same theory, lines 1538–1708 | [ReencryptGames](FO_TT/Reencryption/ReencryptGames.lean), [ReencryptBound](FO_TT/Reencryption/ReencryptBound.lean), [ReencryptLog](FO_TT/Reencryption/ReencryptLog.lean) | `G1_G2` replaces decryption checks by a log search up to a correctness error. `G2_corr_H` preserves the failure witness under hash queries. |
| Same theory, lines 1709–1750 | [ReencryptOracle](FO_TT/Reencryption/ReencryptOracle.lean), [ReencryptCorrectness](FO_TT/Reencryption/ReencryptCorrectness.lean) | `G2_correctness` bounds the probability of a marked plaintext by the correctness failure of TT against AdvCorr. |
| Same theory, lines 1751–1821 | [ChallengeGame](FO_TT/Recovery/ChallengeGame.lean), [ChallengeBound](FO_TT/Recovery/ChallengeBound.lean), [ChallengeRecovery](FO_TT/Recovery/ChallengeRecovery.lean), [BeforeGuess](FO_TT/BeforeGuess.lean) | `G2_G3` resamples the challenge independently. `G3_OW_CPA` bounds recovery by base one-wayness. `OW_PCVA_before_guess` combines these results with spread and correctness. |
| Same theory, counting step of lines 1834–1900 | [ChallengeCount](FO_TT/Recovery/ChallengeCount.lean) | `RO_count` and `G3_count` bound the number of logged messages by qH + qP. |
| Same theory, lines 1822–1998 | [ChallengeGuess](FO_TT/Recovery/ChallengeGuess.lean), [ChallengeQuery](FO_TT/Recovery/ChallengeQuery.lean), [PreConclusion](FO_TT/PreConclusion.lean) | `G3_OW_CPA_query` handles an adversary that queried the message. `pre_conclusion` accounts for both recovery games, transformed correctness and spread. |
| Same theory, lines 1999–2042 | [ReductionCount](FO_TT/ReductionCount.lean), [Conclusion](FO_TT/Conclusion.lean) | `conclusion` reduces OW-PCVA to base recovery, base correctness with factor qH + qP + 2 and the spread term qV · γ. |
| Same theory, lines 2064–end | [ListRecovery](FO_TT/Recovery/ListRecovery.lean), [ListState](FO_TT/Recovery/ListState.lean), [ListBound](FO_TT/Recovery/ListBound.lean), [Tight](FO_TT/Tight.lean) | `conclusion_cpa` reduces OW-PCVA to two base IND-CPA advantages, two correctness errors, spread and message guessing. |

### FO_UU

| EasyCrypt | Lean | Result |
| --- | --- | --- |
| `security/FO_UU.ec`, lines 1–156 | [FO_UU](FO_UU/FO_UU.lean), [UUCorrectness](FO_UU/UUCorrectness.lean) | `correctness_rel` and `correctness` bound the two-oracle KEM failure probability by one base correctness game when qHC = 0 and the message space has at least two elements. |
| Library `PRF.eca`, `FO_UU.ec` lines 157–244, 682–734 | [PRF](Games/PRF.lean), [RejectionGames](FO_UU/Oracles/RejectionGames.lean), [RejectionBound](FO_UU/Oracles/RejectionBound.lean) | `Gm0_Gm1` identifies the signed change in CCA success with the distinguishing gap between a keyed function and a lazy random function. |
| Library `PROM.ec` lines 853–1043 and `FO_UU.ec` lines 737–755 | [FiniteOracle](FO_UU/Oracles/FiniteOracle.lean), [FiniteDistinguisher](FO_UU/Oracles/FiniteDistinguisher.lean), [EagerGame](FO_UU/Oracles/EagerGame.lean), [EagerBound](FO_UU/Oracles/EagerBound.lean) | `pr_RO_FunRO_D` proves eager sampling for distinguishers with init and get. `uu_goal_eager` applies it to the first oracle of Gm1. |
| `FO_UU.ec` lines 260–388, 760–940 | [SimulationGames](FO_UU/Simulation/SimulationGames.lean), [KeyCache](FO_UU/Simulation/KeyCache.lean), [SimulationStart](FO_UU/Simulation/SimulationStart.lean), [SimulationHash](FO_UU/Simulation/SimulationHash.lean), [SimulationDecrypt](FO_UU/Simulation/SimulationDecrypt.lean), [SimulationGuess](FO_UU/Simulation/SimulationGuess.lean), [SimulationBound](FO_UU/Simulation/SimulationBound.lean) | `G1_G2` bounds the difference from replacing decryption by a ciphertext table by the probability of a failed re-encryption check in the hash oracle. |
| Same theory, lines 390–426, 942–966 | [FailureGame](FO_UU/Simulation/FailureGame.lean), [FailureGuess](FO_UU/Simulation/FailureGuess.lean), [FailureBound](FO_UU/Simulation/FailureBound.lean) | `bound_bad` transfers the first failure to the correctness game for the transformed scheme with an eager oracle. |
| Same theory, lines 428–504, 1177–1230 | [IndependentGame](FO_UU/IndependentKey/IndependentGame.lean), [IndependentKey](FO_UU/IndependentKey/IndependentKey.lean), [IndependentBound](FO_UU/IndependentKey/IndependentBound.lean) | `G3adv` proves that an adversary in the independent-key game wins with probability exactly 1/2 under the source losslessness assumption. |
| Same theory, lines 968–1046 | [ChallengeTables](FO_UU/IndependentKey/ChallengeTables.lean), [IndependentGuess](FO_UU/IndependentKey/IndependentGuess.lean), [IndependentFailure](FO_UU/IndependentKey/IndependentFailure.lean), [IndependentTransition](FO_UU/IndependentKey/IndependentTransition.lean) | `G2_G3` bounds the difference from using an independent key by the probability of querying the challenge message when the challenge decrypts correctly. |
| Supplementary bound through inversion | [Inversion estimate](FO_UU/CCAPre.lean#L132) | `cca_to_inversion` bounds the generic two-oracle CCA advantage by a PRF gap, a correctness term, and the inversion event in game 3. |
| Same theory, lines 506–570, 638–673, 1047–1175 | [InversionGame](FO_UU/Inversion/InversionGame.lean), [InversionOracle](FO_UU/Inversion/InversionOracle.lean), [InversionAdversary](FO_UU/Inversion/InversionAdversary.lean), [InversionBound](FO_UU/Inversion/InversionBound.lean), [InversionFailure](FO_UU/Inversion/InversionFailure.lean) | `bound_invert` relates inversion to one-way recovery up to a second correctness failure. `bound_bad2` turns that failure into a correctness game. |
| Supplementary bound with eager oracles | [Eager estimate](FO_UU/CCAPre.lean#L160) | `cca_to_eager_ow` bounds generic CCA advantage by a PRF gap, two correctness probabilities and a one-way success probability. The recovery adversary still examines the eager function. |
| Same theory, lines 570–637, 1232–1339 | [OnlineGame](FO_UU/Online/OnlineGame.lean), [OnlineCount](FO_UU/Online/OnlineCount.lean), [OnlineGuess](FO_UU/Online/OnlineGuess.lean), [OnlineBound](FO_UU/Online/OnlineBound.lean) | `owmod` replaces the table scan by counting fresh matching queries and remembering the latest match. |
| Same theory, `corr_goal_eagerC`, `corr_goal_eagerCI`, `corr_goal_eagerOW`, `conclusion_cca_pre` | [OracleTests](FO_UU/Online/OracleTests.lean), [CCAPre](FO_UU/CCAPre.lean#L83) | `conclusion_cca_pre` gives the PRF, two correctness and OW-PCVA terms with the ordinary oracle. No reduction needs the eager function. |
| Same theory, lines 1340–1413 and losslessness obligations in `conclusion` | [CCACounter](FO_UU/CCA/CCACounter.lean), [CCACorrectnessCount](FO_UU/CCA/CCACorrectnessCount.lean), [CCARecoveryCount](FO_UU/CCA/CCARecoveryCount.lean), [CCALossless](FO_UU/CCA/CCALossless.lean) | The two correctness adversaries use at most `qHT + qHU + 2` and `qHT + qHU + 1` calls. Online recovery uses at most `qHT + qHU + 1` hash calls and zero validity calls. All three are lossless under the corresponding oracle and adversary hypotheses. |
| `FO_UU.ec` lines 1451–1573 | [CCAOracleCopy](FO_UU/CCA/CCAOracleCopy.lean), [CCARecovery](FO_UU/CCA/CCARecovery.lean), [Restrictions](FO_UU/CCA/Restrictions.lean), [conclusion](FO_UU/CCAConclusion.lean#L37), [conclusion_cpa](FO_UU/CCAConclusion.lean#L62) | `conclusion` and `conclusion_cpa` give both generic two-oracle CCA bounds. The latter eliminates the remaining one-way experiment. [CCARecovery](FO_UU/CCA/CCARecovery.lean) collects the intermediate bounds that the audit checks independently. |

### FO_MLKEM

| EasyCrypt | Lean | Result |
| --- | --- | --- |
| `security/FO_MLKEM.ec`, through `go_parametric_corr` | [FO_MLKEM](FO_MLKEM/FO_MLKEM.lean), [ParametricCorrectness](FO_MLKEM/ParametricCorrectness.lean) | Single-oracle scheme, counted oracle and modular decapsulation. The two-oracle correctness experiment has the same failure probability after moving both sample calls forward. |
| `FO_MLKEM.ec`, `correctness_fo_k` | [PairedCorrectness](FO_MLKEM/PairedCorrectness.lean) | The single-oracle correctness error is bounded by the base correctness game when qHC = 0 and the message space has at least two elements. |
| Same theory, `go_parametric`, `same_scheme` | [ParametricCCA](FO_MLKEM/ParametricCCA.lean), [CombinedHash](FO_MLKEM/CombinedHash.lean), [PairedQueries](FO_MLKEM/PairedQueries.lean), [SameScheme](FO_MLKEM/SameScheme.lean) | The CCA game with the single product oracle has exactly the same success probability as the two-oracle game against the adapter. |
| Same theory, `countB1x2`, `conclusion_fo_mlkem` | [CombinedCount](FO_MLKEM/CombinedCount.lean), [TransformSecurity](FO_MLKEM/TransformSecurity.lean) | Every combined query makes at most one call to each underlying oracle. The adapter is lossless and the single-oracle CCA bound follows. |

### Hashed MLWE

| EasyCrypt | Lean | Result |
| --- | --- | --- |
| `MLWE.ec` through `MLWE_H` | [MLWEDistributions](MLWE/MLWEDistributions.lean), [MLWE](MLWE/MLWE.lean) | Independent vector and matrix sampling, point probabilities, losslessness, uniformity, full support and both challenge games. |
| `FLPRG.eca`, `MLWE_PKE_Hash.ec` through `corr_proc` | [FLPRG](Games/FLPRG.lean), [MLWEPKE](MLWE/MLWEPKE.lean), [MLWEGenerators](MLWE/MLWEGenerators.lean), [CPA](MLWE/CPA/MLWECPAGenerators.lean), [correctness](MLWE/Correctness/MLWECorrectnessGenerators.lean) | Exact signed differences for replacing the two generators with ideal draws. |
| `MLWE_PKE_Hash.ec`, `main_theorem` | [First hop](MLWE/CPA/MLWEFirstHop.lean), [second hop](MLWE/CPA/MLWESecondHop.lean), [final game](MLWE/CPA/MLWEFinalGame.lean), [MLWECPA](MLWE/CPA/MLWECPA.lean) | CPA advantage is bounded by the two hashed MLWE gaps plus the two PRG gaps. The final game wins with probability ½. |
| Same theory, `correctness_theorem` | [Noise identities](MLWE/Correctness/MLWENoise.lean), [games](MLWE/Correctness/MLWENoiseGames.lean), [decryption](MLWE/Correctness/MLWEDecryption.lean), [noise split](MLWE/Correctness/MLWENoiseBound.lean), [MLWECorrectness](MLWE/Correctness/MLWECorrectness.lean) | Adversarial decryption failure is bounded by the message-independent noise experiment plus both PRG gaps. |
| Same theory, `kg_same` and `correctness` | [MLWETransform](MLWE/MLWETransform.lean), [MLWEKEMCorrectness](MLWE/Correctness/MLWEKEMCorrectness.lean) | The CPA and correctness games agree across the key-generation interfaces. The single-oracle KEM inherits the noise and PRG bound for qHC = 0. |
| `spec/properties/MLKEMSecurity.ec`, opening lemmas | [Distributions](Instantiation/Distributions.lean) | Parameter constraints, seed law, RO output pair, noise bytes and a concrete list bound. |

### How the reductions compose

For a finite, uniformly sampled message space of size N, the list game
has success probability at most `2 × (MAX / N + CPA advantage)`. The
adversary must return at most MAX entries, including duplicates. The
single-message game uses MAX = 1 and adds the failure probability of the
constructed correctness adversary. These are reductions for stateful
modules subject to the stated separation and losslessness hypotheses.
The 32-byte seed type has N = 2^256. No computational hardness estimate
for an actual ML-KEM adversary follows from these steps alone.

[FO_TT.correctness](FO_TT/Correctness/Correctness.lean) bounds the transformed scheme's
decryption failure probability by `(qHC + 1) × Pr[base failure for B]`.
The adversary must be lossless with a lossless oracle, make at most
`qHC` queries in the counted game and satisfy the module restrictions.
The proof assumes `0 ≤ qHC < N − 1`. The extra position covers the final
message returned by the adversary, even if it never queried that message.

[FO_UU.conclusion_cpa](FO_UU/CCAConclusion.lean) uses two hash budgets whose
sum is Q. It bounds the absolute CCA advantage by twice each of two base
CPA advantages, three base correctness probabilities each scaled by
Q + 3, a fourth correctness probability, the PRF gap and
`2 × (Q + 2) × eps_msg`. The hypotheses include termination and query
bounds for the adversary, private state separation, zero validity queries
for the reduction, qH = Q + 1 and qHC = Q + 2 < N − 1. This is the UU
game with two independent oracles.

[FO_UU.conclusion_fo_mlkem](FO_MLKEM/TransformSecurity.lean) gives the analogous
bound for a single oracle on (message, public-key hash). If qHK bounds
the adversary's queries, Q is now 2 × qHK. The theorem quantifies over
the base scheme, its distributions, the public-key hash and the rejection
function. It still has two CPA advantages, four correctness terms and
a PRF gap on its right-hand side.

[MLWE_PKE_Hash.main_theorem](MLWE/CPA/MLWECPA.lean) and
[correctness_theorem](MLWE/Correctness/MLWECorrectness.lean) supply the two generic
bounds needed to discharge those base games. The latter uses hypotheses
on the encoding errors, decoding within the noise threshold, addition
of bounded errors and the maximum rounding error in the last coordinate.
[MLWE_PKE_Hash.conclusion](MLWE/MLWEConclusion.lean) composes the two CPA and
four correctness bounds. [Losslessness](MLWE/Reductions/MLWELossless.lean) and
[state separation](MLWE/Reductions/MLWESeparation.lean) are proved for the six reductions.
The seventh pair of generator hypotheses, for ROWq, is retained to match
Formosa's interface. The concluding inequality does not use it.

### ML-KEM instantiation

The following concrete results are in `MLKEM.Security.Specification.Formosa`.

| Result | Scope |
| --- | --- |
| [keygen_eq, enc_eq, dec_eq](Instantiation/MLWEOperators.lean) | Matrix orientation, validation, stored fields and rejection under `MatrixTotal` |
| [transform_eq](Instantiation/MLWEInstantiation.lean) | The hashed-MLWE transform instantiates the FO parameters of the source contract |
| [noiseParams and its four laws](Instantiation/MLWEThresholds.lean) | [Codec](Algebra/Codec.lean) round trips, [decoding through noise of size 831 and rounding by at most 104 or 52](Instantiation/MLWECodec.lean) |
| [failure_eq](Instantiation/MLWEProductLaws.lean), [mlweGaps_eq and fo_cca](Instantiation/MLWEChallengeGames.lean) | Equality of the concrete and algebraic noise games and all four MLWE gaps, yielding the contract's right-hand side for the FO game |
| [cca_eq and mlkem_spec_security_pre](MLKEMSecurityPre.lean) | The specification and FO games have equal advantage. The bound assumes the seven generator pairs with costs `hs + prf` and `prf`. |
| [sampler_real](Instantiation/Generators/CBD2Sampler.lean), [sampler_ideal](Instantiation/Generators/CBD2RandomFunction.lean), [sampler_rf](Instantiation/Generators/CBD2Distribution.lean) | The nonce loop computes the PRF vector or samples independent CBD2 polynomials, with the next nonce still fresh |
| [kg_prg_bound, enc_prg_bound](Instantiation/Generators/MLKEMGeneratorBounds.lean) | The concrete generator games imply bounds of `hs + prf` and `prf` on a common coefficient-domain trial |
| [cpa_hybrids and corr_hybrids](Instantiation/Generators/MLWETrials.lean) | The three trial probabilities agree with the endpoints and middle game of each generic reduction |
| [mlkem_spec_security](MLKEMSecurity.lean) | The full specification bound follows from the original premises for both supported parameter sets |

[MLWE_PKE_Hash.correctness](MLWE/Correctness/MLWEKEMCorrectness.lean) already composes
the correctness result with the single-oracle transform. The noise
failure probability and distinguishing advantages are inputs to the
bounds. They have no numerical estimates here.

## Differences from the source

### Games and probability

* The LorR proof uses exact probabilistic Hoare sequencing on the local
  coin. This combines the auxiliary game, event partition and two
  half-probability calculations. It allows arbitrary shared global state.
* Gaudi uses explicit global slots for module restrictions across files.
  `BOWp.main` is an extra procedure outside its advertised interface, so
  the proof accesses it with curried `Module.app`. In `ow_perfect` a
  one-sided call and frame rule handle the suffix. Matching decryption
  first avoids swapping two calls with global destinations.
* The random-oracle CPA proof uses equality of the whole initial memory
  and `equiv_sim` through the five calls. Only the game sees `init`.
  Oracle interfaces project the applicable procedures from Gaudi's
  `PROM.FullRO`. The PKE CCA game accepts both oracle paths. Its type
  does not enforce the source's per-procedure annotation `guess {O.dec}`.
  No result here relies on that game. The KEM CCA interface has no such
  annotation.
* The guessing lemma fixes the entire starting memory and treats the
  complementary event explicitly. Its proof works even if the run has
  total mass below one. The local map search returns a key and value by
  `List.find?` on the bindings, which has the same first-match behavior
  as EasyCrypt's index and lookup.
### Re-encryption and recovery

* In `corr_generalize`, Gaudi pairs the key-generation samples directly.
  The proof factors out the oracle comparison as `corr_oracle` and names
  `glob A` in the invariant so the call rule preserves both keys. See
  [the migration notes](../../../GAUDI_PORT.md) for a minimal example.
  `WithUnit` adapts the nullary game to the guessing lemma's unit input.
  `logged_eq` proves the adapter preserves the probability of interest.
* The query invariant in [QueryInvariant](FO_TT/Correctness/QueryInvariant.lean) says that
  every stored key occurs in the log outside the guessed index. This
  implies both branches of the source invariant. The eager-to-lazy game
  comparisons use Gaudi's `RO_LRO_D`, which requires countable outputs.
  The source uses 32-byte randomness in ML-KEM, a finite type here.
* Gaudí's [procedure rules](https://github.com/dominique-unruh/gaudis-crypt/blob/10a4ad1a71ca03ef63c5657dee15330f5f81738d/GaudisCrypt/Logic/ECConseqHoare.lean) add a Hoare fact
  to a relational judgment. [Corr_Adv_queryA](FO_TT/Correctness/QueryA.lean)
  passes the left-hand bound to Gaudí's `equiv_conseq` with
  `prhlProc_and_hoare_left`. [Corr_Adv_queryB](FO_TT/Correctness/QueryBound.lean)
  adds the same bound on the right with `prhlProc_and_hoare_right`.
  [MoveToBase](FO_TT/Correctness/MoveToBase.lean) and
  [ChallengeQuery](FO_TT/Recovery/ChallengeQuery.lean) use
  `equiv_call (_ : _ ==> _)` and supply the proved judgment in the
  `callee` case. This preserves the caller's untouched variables.
* `Corr_Adv_queryB` retains the guessed index explicitly across the
  adversary call. `corr_preparepnp` moves the draw past key generation
  on the left. The two executions may diverge after that index. The
  separate `last_query` proof checks the final call in both games and
  `Aligned.first_failure` transfers the first failure using equal log
  prefixes and equal oracle values on the prefix.
* The validity games give the adversary only `get`, `cvo` and `pco`.
  `CountInit` handles counter initialization outside this interface.
  The `PCO_PCO2` proof is split into the
  two eager-to-lazy equalities and two comparisons of the plaintext
  checks. The Gaudi adversary call rule requires countable ciphertexts,
  which holds for fixed-length byte arrays.
* The hybrid argument uses the tests in EasyCrypt's `HybOrcl` body.
  Its introductory comment reverses the order. The code calls the
  right oracle before the selected index and the left oracle after it.
  `WLR_shift` holds for all integer indices. This lets `Hybrid0` compare
  the two endpoints by shifting from 0 to −1. For a positive bound,
  `Mean_uni` and a telescoping sum give the factor q.
* The port targets `Hybrid_restr` directly. The fixed-index left game at
  zero agrees with the counted left game on all executions. The right
  game agrees up to the query bound. Its counter never decreases, so
  the bound on `Rn` alone suffices. EasyCrypt assumes a bound for every
  counted oracle. This avoids the intermediate unrestricted theorem and
  several counting wrappers. We retain the source losslessness hypotheses.
  The event observes the pair `(glob A, glob Ob)`, the number of calls
  and the result. Agreement on the two modules lets `byequiv` transport
  the event directly.
* The array distributions are uniform on fixed vectors via a bijection
  with functions from positions to bytes. EasyCrypt maps lists to arrays.
  Both constructions have the same finite uniform law. The Lean proof
  establishes the properties used by the reductions directly.
* The hybrid argument uses countability of both key types and ciphertexts.
  [The hybrid application](FO_TT/Validity/CiphertextHybrid.lean) passes
  `G0` directly and carries the caller's exclusions in
  `Module.varset (by ec_region A, Z)`. The oracle must avoid both sets
  even if the wrapper ignores its argument. Gaudí supports the two-premise form
  `hoare_conseq (: _ ==> Q) (: _ ==> R)`. In [corr_red_count](FO_TT/ReductionCount.lean)
  the first premise preserves the counter invariant and the second applies
  the adversary's query bound.
  Gaudi's [`hoare_call (: inv)`](https://github.com/dominique-unruh/gaudis-crypt/blob/10a4ad1a71ca03ef63c5657dee15330f5f81738d/GaudisCrypt/Logic/ECHoareCallOracles.lean)
  generates one goal per oracle procedure, followed by the code before the
  call. It handles named adversary procedures such as
  [`A(H,V).find`](FO_TT/Validity/CiphertextCount.lean) and
  [`A(H,D).guess`](FO_MLKEM/CombinedCount.lean) directly.
* The selected-query experiment takes the already applied game in
  `H_bad_`. The wrapper `HA0` supplies the two remaining arguments to
  `HybGame` because Gaudi packages module arguments as a single tuple.
  The proof separates the two simulations from `RO_LRO_D` and the
  up-to-bad argument. The extra bad flag and counter must be private.
* The selected call counts successful and unsuccessful attempts. The
  instrumented oracle explicitly guards its draw with `c < 1` for Gaudi's
  failure event lemma. The coupling proves that on the selected call
  the counter is zero and the key is in the support of key generation.
  Before selection it suffices to show that a message distinct from
  the challenge and absent from the log is absent from the oracle.
  This is the needed direction of EasyCrypt's `eq_except`. The wrapper
  `Selected` retains a syntactically visible call to the instrumented
  procedure. The spread inequality is a hypothesis on base encryption.
* Gaudi's two-sided [`equiv_ecall`](https://github.com/dominique-unruh/gaudis-crypt/blob/10a4ad1a71ca03ef63c5657dee15330f5f81738d/GaudisCrypt/Logic/ECEcallEquiv.lean)
  evaluates logical arguments in the two states immediately before the calls.
  [The paired decapsulation proof](FO_MLKEM/SameScheme.lean) uses the secret
  key from one state and the oracle map from the other.
  `G2_corr_key` separately proves that the adversary's callbacks preserve
  the key and challenge. Gaudí’s `equiv_call` generates a `left_keep`
  obligation for each left oracle in the up-to-bad call in `G2_G3`. Both games
  keep the same secret key and challenge even after the hidden message
  enters the map.
* [OWvsIND](Games/OWvsIND.lean) uses Gaudí's
  [`Procedure.toReal_Pr_split`](https://github.com/dominique-unruh/gaudis-crypt/blob/10a4ad1a71ca03ef63c5657dee15330f5f81738d/GaudisCrypt/Logic/PHoare.lean) to partition an event.
  For an absolute probability difference bounded by the right game's bad event,
  [`byequiv`](https://github.com/dominique-unruh/gaudis-crypt/blob/10a4ad1a71ca03ef63c5657dee15330f5f81738d/GaudisCrypt/Logic/PrTactics.lean) asks for agreement on bad and
  equivalence of the events outside bad. [MuMem](Probability/MuMem.lean)
  supplies finite membership bounds. For an exact
  call with fixed globals, [LorR](Games/LorR.lean) uses
  `phoareStmt_skip_iff` to simplify both occurrences of the same memory
  before generalization. Game proofs use `ec.strict`.
* Gaudi's [`islossless`](https://github.com/dominique-unruh/gaudis-crypt/commit/547ff4dfb2bce1c23f484fbb1e6da66ed0ab0efb)
  handles nested conditionals in the query wrapper. The
  [regression test](../../../tests/Lossless.lean) checks that two calls to an
  abstract oracle leave two losslessness obligations.

* The query guess uses a nonempty index interval of size max(1, qH + qP).
  At zero queries, `count0` forces the map to be empty and the proof
  bypasses guessing. The reduction counts its initial hash call separately.
  `AdvCorr_correctness` packages the repeated correctness step in both
  final reductions. Its explicit global region includes the adversary's
  state and the nine game variables it may touch.

* The list adversary
  inherits a discarded sample from `AdvOW_query` in EasyCrypt.
  `G3_list` uses that sample only for positive qH + qP. The direct
  event implication also removes the need to split on decryption success.

### Two-oracle CCA games

* `Gm1P.O` expands the CCA decryption oracle with the PRF oracle
  fixed as the first argument of `UU1`. Gaudi takes a single tuple
  of module arguments. `RealRO` names the closed pair of random
  oracles. The RF case uses the same oracle on both sides, so
  `equiv_sim` can synchronize the calls directly.

* The finite-oracle argument uses the init and get interface that
  the two-oracle KEM actually exposes to the game. It combines the
  finite table and the function conversion in one loop. Each iteration
  samples the next input's output and preserves coverage of the domain
  by the table plus the remaining list. This avoids a separate library
  for the distribution on functions. The extra initialization in
  `FinMain` is proved lossless using the remaining list length as
  a decreasing variant. All of this enumeration is part of the proof
  games only.

* The simulation uses a pointwise version of Formosa's cache invariant.
  For every ciphertext, list lookup agrees with the second oracle at
  the recovered message if the ciphertext is valid, and with the rejection
  table otherwise. Equality of optional results includes missing entries.
  The left message table contains only correctly decrypting messages
  and extends the right one. This handles the case where a decryption
  fixes a key before the corresponding message is queried.

* The transition to game 3 only needs the tables to agree outside
  the challenge ciphertext and message. The proof uses pointwise equality
  of optional lookups there, so it can drop the separate equality
  of domains. The hash proof handles an encryption collision by using
  deterministic decryption. If another message produced the challenge
  ciphertext, its own check must fail. As in Formosa, the proof treats
  initial failure separately, since then the adversary inputs can differ.

* The one-way simulation uses a dummy secret key. Its observable
  responses depend only on the public key. The `seen` invariant states
  that the matching queries form the empty set until inversion and the
  singleton target after inversion, provided there is no correctness
  failure. This gives the cardinality and unique element facts together.

* The oracle tests share the portion of the game following initialization.
  This lets `FinMain` supply the only initialization. The correctness and
  one-way changes of oracle apply to any reduction with the required
  state restrictions. [Regions](FO_UU/Oracles/Regions.lean) lets reductions
  share a proof that their globals exclude the private oracle tables.

* The counting proofs use Gaudí's `hoare_auto` up to the next call.
  The correctness reductions share a single invariant with an offset for
  the challenge calls. [counted_guess_bound](FO_UU/CCA/CCACounter.lean)
  normalizes the two views of the decryption oracle once for both the
  correctness and recovery reductions.

* The counting callbacks avoid the adversary, any inherited exclusions
  and the counters. Losslessness callbacks avoid the adversary and the
  inherited exclusions. The reductions pass the latter as `Z : Module.Varset`.
  [Restrictions](FO_UU/CCA/Restrictions.lean) lists the exclusions for
  the two-oracle games and the TT clone separately. The [single-oracle
  adapter](FO_MLKEM/TransformSecurity.lean) derives each restriction from
  the original public region `RA`.

### Combining the oracles

* FO_MLKEM extends the UU namespace in place. The two distinguishers
  already initialize both oracles, so `go_parametric_corr` uses the
  library's direct distinguisher theorem twice.

* The combined oracle adapter stores the public-key hash at the start
  of the guess procedure. Formosa stores the public key and recomputes
  its deterministic hash. `linked` relates the challenge hash to the two
  underlying tables and all other hashes to the adapter's private table.
  This stronger invariant lets correctness and CCA use the same
  encapsulation and decapsulation lemmas. `equiv_rnd_dprod` couples the
  two independent draws with one product sample.

* FO_UU also carries the adversary's declared region when applying the
  query and termination hypotheses. The final adapter adds exactly its
  cached hash, counter and private table to that region. The named
  `K_` abbreviations in the final statement are applications of the
  existing adversaries to the adapter.

### MLWE and generator games

* The matrix library uses Mathlib matrices over a commutative ring.
  The dimension is a natural number. The independent sampling law is
  proved recursively on finite tuples. In the second MLWE hop Gaudi
  binds all three challenge arguments together. We move the independent
  encryption draws before message selection on the CPA side.
* The generator proof packs six private variables into two triples.
  An intermediate scheme pairs the final two samples of each triple,
  so two applications of `equiv_rnd_dprod` implement EC's `rndsem*`.
  The proof unfolds `kg` and `enc` directly. We omitted the unused
  `kg_bridge` and `enc_bridge` procedures of MLWE_PKE_HASH_PROC.
  Only the two observed noise components are global in CB.
  The split needs addition of bounded noise but does not use invariance
  under negation.
* The transform overwrites the base operators and losslessness proofs
  of an FO_UU parameter record. The key-generation coupling runs in
  reverse so the map from a seed to a pair of keys is the forward map.

### Concrete algebra and sampling

* [RqRing](Algebra/RqRing.lean) represents the negacyclic ring by 128 quadratic
  factors over the field of order 3329. [NTTInverse](Algebra/NTTInverse.lean)
  proves both inverse laws by orthogonality. [NTTProduct](Algebra/NTTProduct.lean)
  proves that evaluation takes the coefficient convolution with X²⁵⁶ = −1
  to multiplication, and [RqVectors](Algebra/RqVectors.lean) lifts this to matrices.
  The proof avoids introducing a second polynomial quotient type.
* [MLWEProductLaws](Instantiation/MLWEProductLaws.lean) transports the independent
  vector law over that equivalence. The CBD2 distribution is the image of
  a uniform 128-byte block. Its use in the ideal experiments is separate
  from the PRF argument for generating those blocks.

* [The CCA coupling](MLKEMSecurityPre.lean) relates the extended secret
  key to the FO key, including its stored digest. The challenge restriction
  is synchronized. The two oracle tables use different decidable equality
  instances for byte queries, so the proof first normalizes lookups and
  updates by uniqueness of decidable equality.

* [CBD2Distribution](Instantiation/Generators/CBD2Distribution.lean) uses Gaudi's upper and lower
  probabilistic Hoare loop rules for the probability of completing a prefix
  to a fixed output vector. `bypr` gives the exact vector law. In
  [MLKEMGeneratorBounds](Instantiation/Generators/MLKEMGeneratorBounds.lean), `trial_vec`
  adds agreement on the trial's globals to the PRF sampler judgment.
  For the random function, `equiv_call` infers the frame and `ec_globs`
  converts the result to agreement on the trial state.

* [MLWEPackedTrials](Instantiation/Generators/MLWEPackedTrials.lean) pairs independent draws in
  the order required by the algebraic key-generation experiment.
  [MLWETrialSeparation](Instantiation/Generators/MLWETrialSeparation.lean) proves that all seven
  reductions keep the PRF and random-function variables private.
  Gaudi represents the temporary MLWE variables with global slots.
  [MLWEFresh](Instantiation/MLWEFresh.lean) chooses a clone name longer than any name
  in the finite support of the adversary. This discharges `Separated`
  without strengthening `Secure`.

## Correctness and procedure correspondence

[MLKEMCorrectness.lean](MLKEMCorrectness.lean) proves the preliminary and final
failure bounds in the shared random oracle game. [Concrete.lean](Concrete.lean)
specializes them to ML-KEM-768 and ML-KEM-1024. [Correctness.lean](../Libcrux/Correctness.lean)
transfers these bounds to portable Rust.
[Bridges.lean](../Libcrux/Refinement/Bridges.lean) connects the deterministic operations
to the Gaudi key generation, encapsulation and decapsulation procedures.

## Remaining scope

The [generic proof](MLKEMSecurity.lean) takes matrix termination as a
hypothesis because an arbitrary Keccak instance can reject forever.
[Concrete.lean](Concrete.lean) discharges it for the executable
Keccak instance using [permutation and padding proofs](PLAN.md#matrix-termination).
[KeccakSponge.lean](../../Equivalence/Libcrux/Keccak/KeccakSponge.lean) proves agreement of the
extracted portable hashes with this instance.

Formosa's `eta_vals` requires both noise parameters
to equal 2. Lean proves this for 768 and 1024 and refutes it for 512.
Extending the proof to 512 requires a separate treatment of CBD with η₁ = 3.

The source and Rust games share an external random oracle on the message
and public-key hash. [Replay.lean](../Libcrux/Refinement/Replay.lean) also recovers
the deterministic portable calls with the concrete digest. A security
claim for deterministic SHA3-512 needs a separate argument.
