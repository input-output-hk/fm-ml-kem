# Where the ML-KEM security proofs repeat themselves

## Update for Gaudí main

The survey below records the earlier branch at `a9f8277`. Its advice
about `with glob` and the region classes is historical. See the [updated
port report](GAUDI_PORT.md#update-to-gaudí-main) for the current interface.
Repeated restriction lists now share named sets. The extra argument
`Z : Module.Varset` records inherited exclusions at wrapper applications.
The [security audit](SECURITY_FIDELITY.md) checks the grouped sets against
their original contents.

The specification now has 16,382 lines and 30 explicit `fp_disjoint`
calls. The 54 former declarations used 21 distinct exclusion lists.
Grouping the lists and using `T.tightVars` across the clone boundary
removed the local `restrictions` elaborator.

### Proof cleanup

The cleanup removed 72 lines overall across 31 Lean files. Of the 13
local tactic definitions, three remain. The [tactic review](GAUDI_PORT.md#local-tactic-review)
explains where Gaudí still needs help with one-sided oracle preservation,
an absolute probability difference and two Hoare postconditions.

| Repetition | Current proof |
| --- | --- |
| Five independent losslessness proofs for the MLWE reductions | [Three shared steps](MLKEM/Security/Specification/MLWE/Reductions/MLWELossless.lean) transfer the same premise through the recovery adversary, the two-oracle game and the adapter. The module took 28 s on two CPUs, down from 241 s. Its local heartbeat limit fell from 3.2 million to 1.5 million. |
| Repeated oracle normalization | [One bound](MLKEM/Security/Specification/FO_UU/CCA/CCACounter.lean) supplies the count to both correctness and recovery. |
| Repeated declaration setup | [AdversaryState.declarations](MLKEM/Security/Specification/FO_MLKEM/TransformSecurity.lean) supplies three declarations. Additional restrictions use the same inclusion proof. |
| Eight key-generation proof scripts | [Two grouped proofs](MLKEM/Security/Specification/Instantiation/Premises/SplitKeygen.lean) choose the PRF or random-function lemma with `on_goals`. They share the `mlkem_trial` simplification set with encryption. |

## Original survey

This map covers the 187 Lean files under
[Security/Specification](MLKEM/Security/Specification) on
`port/gaudi-glob-definition2` with Gaudí `c8be13d`.
The [port report](GAUDI_PORT.md) records verification and build times.

## What changed after the survey

The specification went from 17,194 to **16,507 lines**. The cleanup
removed 687 lines overall across 103 files. All 141 module declarations
and their exclusion lists stayed in place.

| Change | Scope | Where to review it |
| --- | --- | --- |
| Share count and losslessness premises | Seven scoped macros at 87 sites. The theorem still names each hypothesis in its original argument position. | [ChallengeQuery](MLKEM/Security/Specification/FO_TT/Recovery/ChallengeQuery.lean#L51-L55) and [CCALossless](MLKEM/Security/Specification/FO_UU/CCA/CCALossless.lean#L28-L49) |
| Resume the two theory contexts | 43 uses of [`tt_variables`](MLKEM/Security/Specification/FO_TT/FO_TT.lean#L193-L201) and 56 of [`uu_variables`](MLKEM/Security/Specification/FO_UU/FO_UU.lean#L116-L125) replace 650 lines. | [CorrectnessLog](MLKEM/Security/Specification/FO_TT/Correctness/CorrectnessLog.lean#L11) and [SimulationGuess](MLKEM/Security/Specification/FO_UU/Simulation/SimulationGuess.lean#L11) |
| Reuse the counted hash proof | [`counted_hash_ll`](MLKEM/Security/Specification/FO_MLKEM/CombinedCount.lean#L28-L38) handles the wrapper once for `B1x2_ll` and five MLWE reductions. Their heartbeat limit fell from 4.8 million to 2 million. | [MLWELossless](MLKEM/Security/Specification/MLWE/Reductions/MLWELossless.lean#L27-L67) |

The two [Gaudí investigations](#two-gaudí-investigations-to-discuss) remain
open. Use [CCARecovery](MLKEM/Security/Specification/FO_UU/CCA/CCARecovery.lean#L113-L142) to check
whether both correctness applications can use ordinary module arguments
while invalid state restrictions still fail.

## How to read the shared premises

On Gaudí main the first argument is the adversary and the second
supplies additional exclusions. In particular
`CorrCount(A, A)` in [QueryA](MLKEM/Security/Specification/FO_TT/Correctness/QueryA.lean#L56-L59)
excludes A alone in addition to the counters, since repeating a set in
a union leaves it unchanged. Elsewhere `CorrCount(A, Z)` passes the
inherited exclusions separately.

| Premise | Uses | Definition |
| --- | ---: | --- |
| `CorrCount` | 6 | [FO_TT](MLKEM/Security/Specification/FO_TT/FO_TT.lean#L203-L206) |
| `PCVACount`, `PCVALossless` | 22, 16 | [ValidityGames](MLKEM/Security/Specification/FO_TT/Validity/ValidityGames.lean#L55-L66) |
| `CCAx2Count`, `CCAx2Lossless` | 11, 21 | [RejectionGames](MLKEM/Security/Specification/FO_UU/Oracles/RejectionGames.lean#L48-L59) |
| `CCALossless` | 6 | [CombinedCount](MLKEM/Security/Specification/FO_MLKEM/CombinedCount.lean#L20-L23) |
| `HybridLossless` | 4 | [HybridRight](MLKEM/Security/Specification/Probability/HybridRight.lean#L18-L22) |

The macros use `set_option hygiene false in` only at their definitions
so section names, oracle projections and counters resolve as written in
the consuming theory. Changing a name in a template can affect every
use. Check expanded signatures after such edits. The one-line premises
and the two single-oracle count premises with a local `qHK` stay explicit.

## Survey before the cleanup

The survey counts and timings describe the port after removing explicit
footprints and **before** sharing the declarations. Links point to the
corresponding code today. The main baseline is `67cadeb`.

### How much text repeated?

| Source pattern | Lines on main | Port lines | Occurrences | Distinct texts | Lines after the first copy |
| --- | ---: | ---: | ---: | ---: | ---: |
| Theory context starting with the five PKE types | 708 | 668 | 103 | 5 | 641 |
| `declare module`, including exclusions | 363 | 355 | 141 | 75 | 184 |
| `A_ll` losslessness premise | 127 | 127 | 54 | 6 | 115 |
| `A_count` query premise | 172 | 172 | 41 | 5 | 156 |
| **Total** | **1,370** | **1,322** | **339** | **91** | **1,096** |

These four patterns predate the port. The last column counts identical
text in later occurrences, including the lines needed to invoke any shared
declaration. It is an upper bound on the repeated text available for review.
Identical syntax can refer to different clones or local instances.

| Area | Files | All lines | Context | Module declarations | Both premises | Explicit `fp_disjoint` | `declared_of_region` applications |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| FO_TT | 47 | 4,325 | 262 | 138 | 159 | 0 | 0 |
| FO_UU | 45 | 3,841 | 288 | 145 | 107 | 14 | 10 |
| FO_MLKEM | 9 | 852 | 63 | 16 | 10 | 5 | 2 |
| MLWE | 22 | 1,765 | 35 | 23 | 11 | 6 | 0 |
| Instantiation | 19 | 1,971 | 7 | 6 | 0 | 7 | 7 |
| Other specification files | 45 | 4,440 | 13 | 27 | 12 | 4 | 0 |
| **Total** | **187** | **17,194** | **668** | **355** | **299** | **36** | **19** |

The middle three columns count lines. The last two count occurrences.
TT and UU together contain 1,099 of the 1,322 lines (83%). TT alone has
559 of these lines with no explicit disjointness tactic.

### Premises and theory contexts

* Across all files, **124 lines** come from 39 copies of premises
  already present in the same file (56 lines of losslessness, 68 of query
  counts). Sharing a premise as a section variable can reorder arguments.
  For example, `BUUC_ll` takes `h` before `A_ll`. Moving `A_ll` to the front
  changes positional calls.
* The [seven-line context](MLKEM/Security/Specification/FO_UU/Simulation/SimulationGuess.lean#L11)
  occurs 56 times. The [six-line context](MLKEM/Security/Specification/FO_TT/Correctness/CorrectnessLog.lean#L11)
  occurs 43 times. The longer form adds `key`, `K` and their instances.
  Replacing these 650 lines with 99 one-line uses would save at most **551
  lines** before implementation costs. A common import alone cannot reopen
  Lean section variables. See [Gaudí's parameter application](https://github.com/dominique-unruh/gaudis-crypt/blob/c8be13da796e46fc2603cde5181aa3cbd9814b19/GaudisCrypt/Syntax/Theory.lean#L146-L158)
  for the name lookup. A new parameter record would change the interface.
  The other four contexts remain explicit.
* Count and losslessness are real premises. Keep the oracle binders, permitted
  state, budgets, direction of implications and quantifier order visible at
  the security boundary. [SecurityContext](MLKEM/Security/Specification/SecurityContext.lean#L19-L24)
  already groups the five state facts separately.

### Exclusion lists require a different strategy

Of the 141 module declarations, 54 use `with glob`. Among declarations of
`A`, even the same module type has several different contracts.

| Interface | Declarations | Distinct written exclusion sets | Names per list |
| --- | ---: | ---: | ---: |
| `KEMROMx2.CCA_ADV` | 35 | 9 | 7–30 |
| `PKEROM.PCVA_ADV` | 29 | 10 | 4–38 |
| `KEMROM.CCA_ADV` | 9 | 2 | 5–13 |
| `PKEROM.CORR_ADV` | 8 | 1 | 8 |

A union of the exclusions would rule out previously admissible adversaries.
Even the last row has forms with and without a named region. Keep
[`uuState` and `ttState`](MLKEM/Security/Specification/FO_UU/CCA/Restrictions.lean#L14-L17) separate.
Compare a candidate's resolved names with the original list in each clone.
The earlier port used `with glob RA` when later premises referred to that region.

## What remains of the restriction work?

Explicit procedure footprints have disappeared. The port went from 84
visible `fp_disjoint` occurrences before cleanup to 36 today (23 on the
older framework on main). These check global state. Two of the 36 are
defaults in [declared_of_region](MLKEM/Security/Specification/FO_UU/Oracles/Regions.lean#L8-L11),
which combines a module inclusion and a region separation. Gaudí also
[generates checks for module binders](https://github.com/dominique-unruh/gaudis-crypt/blob/c8be13da796e46fc2603cde5181aa3cbd9814b19/GaudisCrypt/Logic/ECModuleBinders.lean#L108-L132).

| Location | Explicit tactic / helper | Work being done |
| --- | ---: | --- |
| [CCARecovery](MLKEM/Security/Specification/FO_UU/CCA/CCARecovery.lean#L184-L197) | 10 / 6 | Apply the TT clone, transfer count restrictions and share the copy region across three reductions. |
| [CCAPre](MLKEM/Security/Specification/FO_UU/CCAPre.lean#L42-L54), [EagerBound](MLKEM/Security/Specification/FO_UU/Oracles/EagerBound.lean#L67), [CCAConclusion](MLKEM/Security/Specification/FO_UU/CCAConclusion.lean#L34), Regions | 4 / 4 | Eager oracle comparisons, projection and the two defaults. |
| [ParametricCCA](MLKEM/Security/Specification/FO_MLKEM/ParametricCCA.lean#L94-L100), [TransformSecurity](MLKEM/Security/Specification/FO_MLKEM/TransformSecurity.lean#L35-L47), [SameScheme](MLKEM/Security/Specification/FO_MLKEM/SameScheme.lean) | 5 / 2 | Bound two distinguisher aliases and transport the adapter's state. |
| [MLWESeparation](MLKEM/Security/Specification/MLWE/Reductions/MLWESeparation.lean#L36-L58) | 6 / 0 | Check six reductions against their CPA or correctness coins. |
| [MLWETrialSeparation](MLKEM/Security/Specification/Instantiation/Generators/MLWETrialSeparation.lean#L47-L75) | 3 / 7 | Share one noise separation proof across seven trials. |
| [MLWETrials](MLKEM/Security/Specification/Instantiation/Generators/MLWETrials.lean), [MLKEMGeneratorBounds](MLKEM/Security/Specification/Instantiation/Generators/MLKEMGeneratorBounds.lean#L83-L91) | 4 / 0 | Trial state and the sampler frame. |
| [MLKEMCorrectness](MLKEM/Security/Specification/MLKEMCorrectness.lean), [Probe](MLKEM/Security/Specification/Probe.lean) | 4 / 0 | Concrete clients of the security statements. |

### Two Gaudí investigations to discuss

1. **Compare names under parameterized clone paths.** Start with
   [DG1](GAUDI_PORT.md#separation-of-two-oracle-clones). The generated
   `RO2.RO.m` name and the excluded `RO1.RO.m` share a variable prefix.
   [The solver](https://github.com/dominique-unruh/gaudis-crypt/blob/c8be13da796e46fc2603cde5181aa3cbd9814b19/GaudisCrypt/Logic/Restriction.lean#L419-L430) tries `NameNe` and a
   closed-name fallback. Test two distinct suffixes under the same prefix,
   then repeat with the same oracle twice and require rejection. Check
   whether both distinguisher bounds in ParametricCCA are still needed.
2. **Infer restrictions for constructed modules.** Test the
   [adversary abbreviation](MLKEM/Security/Specification/FO_UU/CCA/CCARecovery.lean#L41-L43)
   `@T.AdvCorr` and the [two uses of `@T.correctness`](MLKEM/Security/Specification/FO_UU/CCA/CCARecovery.lean#L120-L140).
   Also test [when adapter instances enter scope](GAUDI_PORT.md#restrictions-at-a-clone-boundary).
   Check a valid module, a proposed bound missing a read, and a restriction
   excluding a read. Measure search with both the declaration and named
   region available. Retain the shared proofs wherever they express a
   useful common bound.

These are separate tests. Proving two names distinct will not by itself
control instance search. The 19 helper applications indicate where to
retest, with no guarantee that all 19 can be removed.

## Where the time goes

The last two incremental build logs give a successful module time for
136 of the 187 files. The first run stopped partway through and the next
completed. These are the latest available Lake times per file, with six
Lean threads and parallel jobs. They overlap and cannot be summed or
used as a before/after comparison. See the [build log summary](GAUDI_PORT.md#elapsed-times).

| File | Seconds | What to investigate |
| --- | ---: | --- |
| [MLWELossless](MLKEM/Security/Specification/MLWE/Reductions/MLWELossless.lean) | 176 | Five short proofs about nested calls, measured below. |
| [InversionFailure](MLKEM/Security/Specification/FO_UU/Inversion/InversionFailure.lean) | 125 | Separate generation of `BUUCI` from the loop proof in `bound_bad2`. |
| [OnlineGame](MLKEM/Security/Specification/FO_UU/Online/OnlineGame.lean) | 92 | Module definitions alone. This file contains no theorem proof. |
| [FailureGame](MLKEM/Security/Specification/FO_UU/Simulation/FailureGame.lean) | 91 | Time construction of the oracle and reduction modules. |
| [SimulationGuess](MLKEM/Security/Specification/FO_UU/Simulation/SimulationGuess.lean) | 74 | Relational calls and their invariants. |
| [FailureBound](MLKEM/Security/Specification/FO_UU/Simulation/FailureBound.lean) | 68 | Time the proof of `bound_bad` separately. |
| [CCARecovery](MLKEM/Security/Specification/FO_UU/CCA/CCARecovery.lean) | 64 | Most visible restriction work, measured below. |

The first six have zero visible `fp_disjoint` or `declared_of_region` uses.
The number of `maxHeartbeats` settings rose from 50 to 61, with 28 now
at a million or more. These limits tell us where to look. They do not measure actual work.

### Five losslessness proofs

Thousands of Lean heartbeats, rounded. The window starts at the initial
`islossless` and ends immediately before `exact paired_get_ll`. It excludes
preliminary `have` proofs, the final application and kernel checking.

| Proof | Initial `islossless` | `apply A_ll((_), (_))` | `all_goals islossless` |
| --- | ---: | ---: | ---: |
| `RIND_lossless` | 24 | 1,324 | 2,632 |
| `ROWLq_lossless` | 76 | 1,322 | 2,739 |
| `RC_lossless` | 389 | 823 | 2,893 |
| `RCI_lossless` | 277 | 823 | 2,893 |
| `RCorr_lossless` | 281 | 877 | 2,948 |
| **Share of measured work** | **5.2%** | **25.4%** | **69.4%** |

In a separate copy of `RIND_lossless`, making the two implicit restrictions
explicit cost about **984k** for the hash oracle and **340k** for decryption.
Together they account for nearly the entire `apply` step in this example.
The subsequent losslessness goals cost **2.60 million** for
`CountK(BH(Counted(H2BOWMod(T.AdvH)))).get` and **33k** for decryption.
[Gaudí's tactic](https://github.com/dominique-unruh/gaudis-crypt/blob/c8be13da796e46fc2603cde5181aa3cbd9814b19/GaudisCrypt/Logic/PHoareRnd.lean#L761-L790) recursively opens concrete
callees. The original `B1x2_ll` already proved the counted hash call
from the two abstract getters. [CombinedCount](MLKEM/Security/Specification/FO_MLKEM/CombinedCount.lean#L86-L93)
now uses the shared lemma directly.

**Pilot in a scratch copy.** I extracted that local proof into a private
lemma for `CountK(BH(H)).get` with two premises, `islossless H.get1` and
`islossless H.get2`. Applying it before opening the two getters reduced
the hash step of `RIND_lossless` from 2.60 million to about **11,500**
heartbeats. This excludes the one-time proof of the helper. All five
proofs checked with the helper. Each uses only `propext`, `Classical.choice`
and `Quot.sound`. The table measures the pilot before integration.

| Instrumented copy of MLWELossless | Original | Shared hash proof |
| --- | ---: | ---: |
| Five proof windows together, millions of heartbeats | 20.32 | 7.29 |
| After applying `A_ll`, millions of heartbeats | 14.10 | 1.07 |
| Whole file including helper, elapsed seconds | 199.81 | 68.58 |

Each file ran once under `lake env lean` with six threads. Other work was
running during the original measurement. The heartbeat reduction is the
stronger evidence. Repeat the timings under matched load before projecting
build savings. In the pilot the `A_ll` applications now account for about
71% of the measured work, making their implicit restrictions the next
performance target. The integrated version removes the redundant private
`paired_get_ll` proof.

### Expensive and verbose are different in CCARecovery

The two short [conclusion applications](MLKEM/Security/Specification/FO_UU/CCA/CCARecovery.lean#L77-L80)
used 677k and 429k heartbeats respectively, including the count argument
and elaboration. Each long explicit `@T.correctness` application used about
112k. The [copy region](MLKEM/Security/Specification/FO_UU/CCA/CCARecovery.lean#L190-L194) used 3k
and the three declarations using it together cost 115k. The explicit
applications are good readability targets. For speed, first isolate the
work in the two conclusions before attributing it to a particular tactic.

## What to leave alone for now

* **Proof scripts.** A textual scan of 502 theorem and lemma bodies found
  473 different scripts. Of the 29 extra copies, 15 are just `islossless`
  or `fp_disjoint`. A project-wide tactic wrapper would have little to remove.
* **Framing.** Fourteen of 22 `ec_globs` calls occur in
  [SplitKeygen](MLKEM/Security/Specification/Instantiation/Premises/SplitKeygen.lean#L70-L94) and
  [SplitEncryption](MLKEM/Security/Specification/Instantiation/Premises/SplitEncryption.lean).
  All eight `equiv_call_frameless` calls use one shared `trial_vec` lemma.
  Keep [explicit adversary agreement](MLKEM/Security/Specification/FO_TT/Correctness/CorrectnessLog.lean#L69-L77)
  where it preserves the caller's frame. The [small reproducer](GAUDI_PORT.md#reproduction)
  is the place to test a future Gaudí change.
* **Distinct games.** Upstream [MLWE_PKE_Hash.ec](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L911-L959)
  names separate oracle adapters and carries seven generator terms.
  Retain the distinct trials and events. Share the proof that a family
  preserves state where possible.
* **Local support.** The seven [Gaudí helper files](MLKEM/Security/Specification/Gaudi) total 217
  lines. The 68 local `ec_random` registrations have 12 forms. Broadening
  their scope could affect proof search. Keep the registrations local.

## How to check the map and future changes

Source counts include blank lines in file sizes (195 files and 17,923
lines on main). For pattern counts, ignore comments and strings, join
indented continuations of `variable` and `declare module`, and match
line-leading `(A_ll :` and `(A_count :` through the balancing parenthesis.
Compare the complete text with whitespace collapsed. For the exclusion
table compare sets of written identifiers after a minus sign. For the
proof sample, take top-level `theorem` and `lemma` blocks through the next
unindented command and compare the text after the first `:= by`.
These are textual estimates. They miss renamed or partially shared proofs.

To reproduce the timing split, use a scratch copy inside the repository
and run `LEAN_NUM_THREADS=2 lake env lean -j2 <copy>.lean`. Insert
`run_tac Lean.logInfo m!"{← IO.getNumHeartbeats}"` at each boundary in
one proof. Divide consecutive differences by 1,000 for Lean's
`maxHeartbeats` units. For the restriction diagnostic only, replace the
`apply` with `refine @A_ll _ ?hash _ ?dec ?_ ?_`, time each
`case hash => fp_disjoint` and `case dec => fp_disjoint`, then time
`islossless` on each remaining goal. The readings include instrumentation
overhead. Keep the canonical application in the source.

For future changes, compare expanded signatures, ordered binders, exclusion
sets, the seven definitions and axiom dependencies using the
[port audit](GAUDI_PORT.md#verification-method). Recheck the libjade
judgments, positive and negative restriction cases, build and kernel replay.
Report elapsed times for the same targets, thread count and cache state.
