# Port to Gaudí glob-definition2

## Gaudí on Lean 4.37.1

The current pin is [`10a4ad1a`](https://github.com/dominique-unruh/gaudis-crypt/commit/10a4ad1a71ca03ef63c5657dee15330f5f81738d).
[Gaudí PR #4](https://github.com/dominique-unruh/gaudis-crypt/pull/4) supplies
the probability and consequence rules previously defined in `Gaudi/Events.lean`,
`Gaudi/HoareAnd.lean` and `Gaudi/ConseqHoare.lean`. The port now uses Gaudí's
tactics directly.

| Gaudí rule | Migrated uses | Purpose |
| --- | ---: | --- |
| `byequiv` on an absolute difference | 7 | Bound an absolute probability difference by the right game's bad event. |
| `Procedure.toReal_Pr_split` | 3 | Split an event by a predicate on the return value and final memory. |
| Two-premise `hoare_conseq` | 6 | Prove the counter invariant and the adversary bound separately. |
| `prhlProc_and_hoare_left` and `prhlProc_and_hoare_right` | 7 | Combine a procedure equivalence with a unary Hoare judgment. |

The incremental `lake build` took **830.01 seconds** on three CPUs and
included all three axiom audits. The printed types and axiom lists of
361 declarations and the seven security definitions matched the reports
from `eb598da1` byte for byte. All 762 probability and game judgments
were unchanged. The fidelity checker reported 91 of 91 clean judgments.

### Previous pin on Lean 4.37.1

The previous pin was [`eb598da1`](https://github.com/dominique-unruh/gaudis-crypt/commit/eb598da10e8178c911565c82689ebaeb978cac60).
This revision fixes [the section binder issue](#an-unused-restricted-module-becomes-a-parameter-of-another-module).
The original reproducer now gives `Wrapped : String → Adv →ₘ Adv` with
the unrelated adversary in scope. Gaudí’s `equiv_call` also splits left
oracle preservation into individual `left_keep` goals. This replaces
the local `upto_left_oracles` tactic in five proofs and the manual split
in `queryB_inv`.

A clean project build at this pin took **773.05 seconds** on three CPUs
with third-party dependencies cached. Lake rebuilt all 339 project modules,
including both generated models, the equivalence proofs, the specification
and Rust security proofs, and the three axiom audits. The timing excludes
regenerating the models from Rust. Available memory stayed above 21 GiB
at the one-second samples. The printed types and axiom lists of all 361
audited declarations matched the results at `5252fce` byte for byte.

The initial Lean 4.37.1 port used [`5252fce`](https://github.com/dominique-unruh/gaudis-crypt/commit/5252fce51110bfca880b6edb20b48f03bcf9df6c).
Gaudí moved its Rust examples and the SHA-3 fidelity checker out of the
framework. This removes the SymCrypt name collision. The libcrux proofs
now use a [separate Aeneas dependency](#libcrux-on-lean-4371).

### Initial compatibility check at ML-KEM `3b8e554`

With two CPUs and the Mathlib cache, `lake build` failed after 374.6 seconds.
At least 16 GiB remained available at the five-second sampling points.
The first failures in the import graph blocked the security audit.
The [security port](#security-port) below resolves the first three.

| Module | Failure | Result of an isolated check |
| --- | --- | --- |
| [HybridRight](MLKEM/Security/Specification/Probability/HybridRight.lean#L50) | `all_goals try assumption` times out even at 600,000 heartbeats. | The file passes at 450,000 when `all_goals assumption` follows the explicit oracle cases. |
| [NTTProduct](MLKEM/Security/Specification/Algebra/NTTProduct.lean#L102) | `simp` reaches its recursion limit. | Rewriting with `QuadraticAlgebra.mk_eq_add_smul_omega` and `Algebra.smul_def` passes. |
| [KeccakPermutation](MLKEM/Models/Gaudi/KeccakPermutation.lean#L30) | The rotation lemma uses a propositional conditional. | Rewriting with `ite_eq_left` and `ite_eq_right` before `omega` passes. |
| [Externals](MLKEM/Models/Libcrux/Externals.lean#L1) | Lake cannot resolve `Aeneas`. | The previous backend and the precompiled library used by Nix target Lean 4.31.0. |

The three proof checks used temporary copies with unchanged statements.
The FIPS 203 audit and kernel replay, all 112 Keccak comparisons and the
nested-oracle test passed. The interpreted ACVP runner prints a new
`linter.concreteInstances` warning before its count, which the Python
driver rejects. Suppressing that one linter at the command line let all
270 cases pass in 85 seconds. Nix flake evaluation passed with
`--no-build`. At this point the fidelity script still expected Gaudí's old
`scripts/ec_fidelity.py`. Running the checker from `98ff6bf` separately
against libjade `519f154` gave 91/91 clean judgments.

### Security port

The security audit has its own build target and does not import Aeneas.
Run these commands from the repository root after installing the Mathlib cache.

```sh
lake build MLKEM.Security.Specification.Audit
lake env lean tests/SecurityAdmissibility.lean
lake env lean tests/Lossless.lean
lake env leanchecker -v MLKEM.Security.Specification
```

The hybrid proof now discharges the explicit oracle cases before the
remaining losslessness assumptions. In the ciphertext validity game,
`grind only [FMap.domE]` uses the domain rule without saturating the context
with unrelated instances. The MLWE decryption proof reduces the local
bindings before rewriting the NTT product. The adapter still accepts an
arbitrary upper bound `RA` on adversary state.

Gaudí now accepts named regions in `ec_region`. Four UU definitions and six
wrapper applications use the same left-associated unions as before.
The three eager-oracle reductions in `CCAPre` still need their local
declarations. Omitting them leaves three unsolved `Module.Declared` goals.
The `DG1` declaration in `EagerBound` is also needed. Direct `fp_disjoint`
still fails to distinguish `RO2.RO.m` from `RO1.RO.m` under a variable clone
prefix. Removing the two `DKK` bounds in `ParametricCCA` leaves both
lazy-oracle comparisons without a dischargeable disjointness proof.

The MLWE separation proofs now use typed abbreviations for the CPA and
correctness coin sets. Lean 4.37 rejects the union in the old parameterized
notation during quotation checking. The seven trial proofs reuse
`Formosa.noiseState`. The two coin sets and the four UU regions were also
checked against their former expressions by reflexivity.

### Security statements and axioms

Against ML-KEM `3b8e554`, all 762 judgment expressions in the 185 files
under `MLKEM/Security/Specification` are unchanged after removing comments.
These comprise 675 probability expressions, 28 Hoare judgments, 53
equivalences and six probabilistic Hoare judgments.

For the Lean 4.31 comparison we used the saved Gaudí `98ff6bf` audit from
before the FIPS 203 extraction. The only intervening edit under
`MLKEM/Security` qualified `FIPS203.fillPoly.eq_1` in a proof.
Of 316 printed types, 238 matched directly after whitespace normalization.
The other 78 matched after accounting for the move from
`MLKEM.Models.Gaudi` and `MLKEM.Models.Functional` to `FIPS203`.
The same comparison passes for the printed definitions of `Secure`,
`Premises`, `bound`, `Private`, `Applies`, `AdversaryState` and `parameters`.
This compares printed expressions with proof terms hidden.

The combined axiom set for these 316 declarations is unchanged at
`propext`, `Quot.sound` and `Classical.choice`. The axiom sets match
individually for 314, including the final 768 and 1024 security theorems.
Two declarations now also depend on `Classical.choice`.

* `Formosa.rounding` reaches `Nat.mul_mod_mul_left` through the ring
  instance for `ZMod`.
* `FIPS202.keccak` reaches `List.get?Internal` through the sponge output
  lookup.

Both paths reach `Nat.strongRecOn` and `WellFounded.fixF`. In a file
without any project imports, `#print axioms WellFounded.fixF` reports no
axioms on Lean 4.31.0 and `Classical.choice` on 4.37.1. The latter uses
[`Classical.choice` to select the result of recursion](https://github.com/leanprover/lean4/blob/v4.37.1/src/lean/Init/WF.lean#L121-L124).
Neither change adds a premise to a security theorem.

### Security checks on Lean 4.37.1

The [fidelity check](VERIFICATION.md#check-the-easycrypt-proof-index) now
uses the analyzer from `dfirsov/fm-sha3` at `e8f24ef`. It found 123 direct
matches, 12 related links, 91 of 91 clean judgments and 108 auxiliary
theorems. Gaudí's tactic spelling check passed. The
[adversary audit](SECURITY_FIDELITY.md) records the scope of the Lean
and EasyCrypt checks.

The following incremental runs used two CPUs and a one-second memory
monitor with a 6 GiB cutoff. Lake accumulated duplicate import warnings
in an earlier build and aborted with a stack overflow. Matching Gaudí's
`allowNonModules` setting prevented those warnings from propagating.
The successful 233-second run had at least 18.6 GiB available at each sample.
During kernel replay the minimum was 8.7 GiB. The set of replayed modules
exactly matched the 185 tracked specification files.

| Check | Seconds |
| --- | ---: |
| Security audit after the Lake option change | 233.05 |
| Security audit after reusing `noiseState` | 67.61 |
| Print 316 signatures and axiom sets plus seven definitions | 2.63 |
| Adversary admissibility | 25.80 |
| Nested oracle calls | 3.70 |
| EasyCrypt restriction checks | 11.40 |
| Fidelity analyzer and source links | 0.04 |
| Kernel replay of all 185 security specification modules | 151.96 |
| Cached security audit | 1.68 |

### Libcrux on Lean 4.37.1

The [extraction guide](VERIFICATION.md#reproduce-the-rust-extraction)
records the separate translator and Lean backend pins. We regenerated both
models from libcrux `5669b5d` with the existing Cargo lockfile and the same
15 packed ML-KEM and seven SHA-3 entry points. The pinned extractor still
reports two unreachable SHA-3 debug closures. The scripts check and remove
these, their unused iterator declarations and an unused Keccak state clone.
They reject residual `sorry` or `axiom` declarations. Seven stateless array
initializers pass their typed unit environment to preserve the inferred
constant parameters. The proofs now use Aeneas’s `core.array.from_fn` and
its specification in place of the local model.

Aeneas represents Rust computations as interaction trees. [Agrees](MLKEM/Equivalence/Statements.lean)
observes the result, requires a matching deterministic output on success,
rejects failure and requires zero Gaudí termination mass on divergence.
The [matrix loop](MLKEM/Equivalence/Libcrux/Matrix/MatrixLoop.lean)
proves divergence by fixed-point induction in the new order. The proof
uses no extra termination hypothesis.

All 361 types in the saved Lean 4.31 audit matched after the namespace
normalization above. Of the 45 equivalence and libcrux declarations,
nine retained their axiom sets and 36 dropped `Aeneas.Std.core.fmt.Formatter`.
The 316 specification results are unchanged from the security port. All
three build audits now allow only `propext`, `Quot.sound` and `Classical.choice`.

The final runs used at most three CPUs. Available memory stayed above
16 GiB at the one-second samples during the proof builds and replay.
The Lake timings are incremental and exclude the initial Aeneas build.

| Check | Seconds |
| --- | ---: |
| Nix regeneration and byte comparison of both models | 17.44 |
| Final incremental `lake build` including the three audits | 25.33 |
| Cached `lake build` | 0.78 |
| Print 361 signatures and axiom sets plus seven definitions | 3.42 |
| Kernel replay of 3 libcrux model, 120 equivalence and 13 libcrux security modules | 53.34 |

The Nix extraction check and `nix flake check --no-build` passed. The full
Nix formalization check is separate from these Lake results.

## An unused restricted module becomes a parameter of another module

Reported as [Gaudí issue #3](https://github.com/dominique-unruh/gaudis-crypt/issues/3).

On [Gaudí `5252fce`](https://github.com/dominique-unruh/gaudis-crypt/commit/5252fce51110bfca880b6edb20b48f03bcf9df6c) with Lean 4.37.1, declaring an adversary that cannot touch a counter changes the type of an unrelated wrapper that writes the counter. This broke an application of `H_bad_` in the [ML-KEM hybrid proof](https://github.com/input-output-hk/fm-ml-kem/blob/3b8e554dc4041ef2daa93c192697e06e44477d67/MLKEM/Security/Specification/FO_TT/Match/MatchHybrid.lean#L34).

### Reproduction

Save this as `Capture.lean` in a project using Gaudí and run
`lake env lean -Dbackward.isDefEq.respectTransparency.types=false Capture.lean`.

```lean
import GaudisCrypt.Syntax.Theory
import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Logic.DeclareModule

namespace Capture
open GaudisCrypt

moduletype Adv {
  proc main () → Bool;
}

theory_params where
  n : ℤ

module_var Counter.c : ℤ

section
declare module HA <: Adv {-Counter.c}

module Wrapped using (B : Adv) : Adv {
  proc main () : Bool {
    var b : Bool;
    Counter.c <- 0;
    b <- call B.main ();
    return $b
  };
}
end

#check @Wrapped
end Capture
```

### Expected and observed results

`Wrapped` calls only `B.main` and writes `Counter.c`. Its type should be
independent of `HA`. Removing only the `declare module HA` line gives the expected type.

```lean
Wrapped : String → Adv →ₘ Adv
```

With the declaration present, Lean prints

```lean
Wrapped : (cloneName : String) → (HA : Adv) →
  [_gaudiParam0 : Module.Declared HA {Counter.c.globalVarName}] → Adv →ₘ Adv
```

This changes which argument a caller must supply. In ML-KEM the first argument
of the wrapper was interpreted as the unrelated adversary, causing a type mismatch.

The [section binder selection](https://github.com/dominique-unruh/gaudis-crypt/blob/5252fce51110bfca880b6edb20b48f03bcf9df6c/GaudisCrypt/Syntax/ModuleSyntax.lean#L545-L573)
appears to include the restriction instance through the shared clone name,
then include `HA` through the instance. Could the collector keep restrictions
for adversaries actually used by the wrapper while omitting this one?

In ML-KEM we moved `declare module HA` below the wrapper, immediately before
the module that actually uses `HA`.

## Update to Gaudí main on Lean 4.31.0

The checks below used [`98ff6bf`](https://github.com/dominique-unruh/gaudis-crypt/commit/98ff6bf767f76813659c80beadb215a80d6e876d).
The original port and its timings below refer to `c8be13d`. The update
keeps Lean 4.31.0, libjade `519f154` and the local SymCrypt override.

Gaudí removed `with glob R`. The 54 uses in this development now use
ordinary module declarations with explicit exclusions. An intermediate
reduction takes an additional `Z : Module.Varset` where its oracle must
avoid state inherited from the caller. For instance, the ciphertext
hybrid passes `G0` and `Module.varset (by ec_region A, Z)`. This protects
the caller even when the wrapper ignores its argument.

The public [adversary contract](MLKEM/Security/Specification/FO_MLKEM/TransformSecurity.lean)
keeps the original upper bound `RA`, including regions larger than the
actual globals of the adversary. Its five fields spell out the same
declaration, inclusion and three disjointness conditions. The query
and losslessness premises still quantify over oracles avoiding `RA`.
The [security audit](SECURITY_FIDELITY.md) checks the direct EasyCrypt
specialization and compares the sets of reserved names.

### Checks against the original port

* All 361 declarations in the [assumption audit](#verification-method)
  have identical axiom sets at `67cadeb`, `a9f8277` and this update.
  The six concrete and expanded specification results checked in
  [SecurityAdmissibility](tests/SecurityAdmissibility.lean) depend only
  on `propext`, `Classical.choice` and `Quot.sound`. The Libcrux results
  retain the existing Aeneas dependency on `Aeneas.Std.core.fmt.Formatter`.
* Compared with `a9f8277`, 282 printed types match exactly. Of the 79
  changes, 35 are in TT, 37 in UU and the adapter, and four in Hybrid.
  These reflect the new restriction interface. Three also lose unused
  countability assumptions, as detailed in the [cleanup](#proof-cleanup-on-gaudí-main).
  The MLWE conclusion and
  the two expanded Libcrux results differ only by replacing
  `RestrictedRegion` with its [single field, `Disjoint`](https://github.com/dominique-unruh/gaudis-crypt/blob/c8be13da796e46fc2603cde5181aa3cbd9814b19/GaudisCrypt/Logic/Restriction.lean#L48-L57).
  The expanded specification results for both parameter sets print identically.
* A separate Lean comparison proved set equality for all 21 distinct lists
  from the 54 declarations. The repository test covers the six sets used in
  the [EasyCrypt comparison](tests/security_restrictions.py) and the
  full public contract for arbitrary `RA`. The caller can recover the
  old excluded set by supplying `Module.varset RA`. Conversely, for any
  `Z`, take `RA = globalsOfModule A ∪ globalsOfModule Z`. The two
  declarations imply disjointness of that union from the game state.
* A source comparison of the changed Lean files against `a9f8277` found
  all 461 `Pr`, 28 `hoare`, 5 `phoare` and 16 `equiv` expressions unchanged
  after stripping comments. The shared counter lemma adds one `hoare`
  expression. The fidelity checker reported 123 direct proofs,
  12 related links, 91/91 clean judgments and 108 auxiliary theorems.
  The Gaudí tactic checker passed.

### Initial migration timings on Gaudí main

These are incremental runs. Lake reused previously built modules.
The final successful build and verification ran with
`LEAN_NUM_THREADS=2` and CPU affinity limited to two CPUs. During an
earlier attempt a Lean process exceeded two cores despite the environment
setting. Subsequent runs used CPU affinity as well. Memory and pressure
were sampled every four seconds, with a stop threshold of 5 GiB available.
At least 25.1 GiB remained available during the successful build.

| Check | Seconds |
| --- | ---: |
| `lake update gaudis-crypt` | 10.83 |
| Cumulative compilation including failed attempts | 2271.51 |
| Final successful `lake build` (3,359 jobs, included above) | 414.03 |
| Cached `lake build` | 0.97 |
| Comparison of all 21 sets | 25.32 |
| Public interface and six set equalities | 25.27 |
| EasyCrypt comparison | 9.67 |
| 361-declaration audit | 3.53 |
| `tests/Lossless.lean` | 2.42 |
| `tests/keccak.py` (112 checks) | 7.13 |
| `lake env leanchecker -v MLKEM` (334 modules) | 319.85 |

The kernel replay passed with at least 18.81 GiB available. Swap use
held at 2.46 GiB throughout the replay. Lean still reports unused
section variables and the two earlier optional global-set equality
warnings for `AdvCorr` and `BUUOWMod`. Their checked upper bounds
suffice for the restrictions.

## Proof cleanup on Gaudí main

The cleanup leaves the expanded security statements and the five fields
of `AdversaryState` unchanged. The proofs use `state.declarations` to
recover the adapter, UU and TT declarations together. For a separate
private region, `state.excludes` uses the caller's inclusion proof.

* [CCA recovery](MLKEM/Security/Specification/FO_UU/CCA/CCARecovery.lean)
  now uses `T.AdvCorr(B)` and the ordinary `T.correctness` application
  at both clone sites. Each application supplies its checked region.
* The [counter lemma](MLKEM/Security/Specification/FO_UU/CCA/CCACounter.lean)
  converts the decryption oracle's two views once. The correctness and
  recovery proofs use this lemma with different hash modules. Gaudí's
  `hoare_auto` handles the weakest precondition up to the call.
* [Key generation](MLKEM/Security/Specification/Instantiation/Premises/SplitKeygen.lean)
  groups the four identical proof prefixes for each adversary type.
  The random-function case still uses its own oracle proof. The
  encryption proofs use the same named simplification set `mlkem_trial`.
* [MLWE losslessness](MLKEM/Security/Specification/MLWE/Reductions/MLWELossless.lean)
  uses the existing TT recovery and UU losslessness lemmas. The proof
  transfers the adversary premise through `B1x2` once for all five
  reductions. The positive query count is required only for `ROWLq`.

### Local tactic review

The initial cleanup reduced the number of tactic definitions under
`Security/Specification` from 13 to 3. The table records why those three
were needed at the time. Subsequent Gaudí revisions replaced all three.

| Helper | Reason to retain it |
| --- | --- |
| [`upto_left_oracles`](https://github.com/input-output-hk/fm-ml-kem/blob/3b8e554dc4041ef2daa93c192697e06e44477d67/MLKEM/Security/Specification/Gaudi/UptoLeft.lean) | In five up-to-bad proofs the left oracle must preserve state after bad. Gaudí closes constant conditions automatically and leaves the other cases quantified over oracle procedures. This helper splits the goal using Gaudí's own procedure decomposition. |
| [`byequiv_bad`](https://github.com/input-output-hk/fm-ml-kem/blob/2961a41b006e559348ba0b2a64ad63a6f94df19d/MLKEM/Security/Specification/Gaudi/Events.lean) | Gaudí's `byequiv` then accepted only a one-sided probability inequality for this step. The EasyCrypt games use an absolute difference. Applying the probability rule directly triggered the fidelity check in two mapped hops. |
| [Two-premise `hoare_conseq`](https://github.com/input-output-hk/fm-ml-kem/blob/2961a41b006e559348ba0b2a64ad63a6f94df19d/MLKEM/Security/Specification/Gaudi/HoareAnd.lean) | Six proofs split the counter invariant from the adversary bound. Applying the conjunction rule by hand triggered the fidelity check in two mapped proofs. |

Both TT proofs that needed `equiv_call_framed` now invoke
`equiv_call (_ : _ ==> _)` and supply a proof in the `callee` case. This asks for a checked frame
even when an abstract adversary receives a concrete oracle.

In `Corr_Adv_queryA` and `Corr_Adv_queryB`, `change prhlProc _ _ _ _`
exposes the annotated procedure judgment before Gaudí's `equiv_conseq`.
Without this step `Corr_Adv_queryA` reports “not a relational judgment”. For exact calls
with fixed globals, the probability lemmas simplify updates in the
original memory using `phoareStmt_skip_iff`. Generalizing the reads with
`phoare_skip` can separate two occurrences of that memory.

### Verification after cleanup

The comparison with the initial Gaudí main port found identical axiom
sets for all 361 audited declarations. Of the 361 printed types, 358
are unchanged. The only other differences, apart from binder numbering,
are the following removals.

| Declaration | Removed assumptions |
| --- | --- |
| `FO_TT.AdvCorr_correctness` | `Countable pkey` and `Countable skey` |
| `FO_UU.G3adv_half` | `Countable ciphertext` |
| `FO_UU.B1x2_ll` | `Countable pkhash` |

Both expanded security statements print identically to the initial
port. The six concrete and expanded specification theorems and the
four interface tests use only `propext`, `Classical.choice` and `Quot.sound`.
The [EasyCrypt comparison](SECURITY_FIDELITY.md#differences-that-matter-when-reading-the-declarations)
still records the ten exclusions omitted by the standalone non-tight TT
helper. Both the combined application and the final statements retain them.

The following incremental runs used two CPUs and sampled memory every
four seconds. The build attempts include four restarts to incorporate
changes before recompiling dependent modules. At least 23.89 GiB
remained available during compilation.

| Check | Seconds |
| --- | ---: |
| Cumulative `lake build` runs including retries and restarts | 2211.61 |
| Final successful `lake build` (3,358 jobs, included above) | 66.38 |
| Cached build | 1.07 |
| 361-declaration audit | 3.48 |
| Public interface and six set equalities | 24.67 |
| Comparison of all 21 sets | 24.72 |
| EasyCrypt comparison | 9.42 |
| `tests/Lossless.lean` | 2.37 |
| `tests/keccak.py` (112 checks) | 6.98 |
| `lake env leanchecker -v MLKEM` (332 modules) | 313.32 |

Kernel replay passed with at least 18.83 GiB available. The optional
global-set equality warnings for `AdvCorr` and `BUUOWMod` remain. Both
modules have checked upper bounds on their globals.

## Original port at `a9f8277`

The comparison starts at ML-KEM `67cadeb` with Gaudí `459de65`. The target is
Gaudí `c8be13da796e46fc2603cde5181aa3cbd9814b19` on Lean 4.31.0. The EasyCrypt
reference remains libjade `519f154039dbc3af58d638c812843b274cce4552`.

The [boilerplate map](BOILERPLATE.md) compares repeated declarations,
remaining restriction proofs and measured elaboration costs.
The [security audit](SECURITY_FIDELITY.md) traces
adversary restrictions and oracle access through the IND-CCA reductions.

## Dependency scope

The upstream SymCrypt package defines a Lake library named `MLKEM`. Lake
therefore looks for each of this project's imports under both projects,
including paths that do not exist in SymCrypt. Only Gaudí's Rust SHA-3
examples need that package. The [local override](https://github.com/input-output-hk/fm-ml-kem/blob/3b8e554dc4041ef2daa93c192697e06e44477d67/lake/symcrust/lakefile.toml)
keeps the existing Lean module names and deliberately leaves those examples
outside this build. The ML-KEM proof still uses the pinned Aeneas dependency.

## What changed in ML-KEM

* The game proofs use the judgment-specific `equiv_auto`, `hoare_auto` and
  `phoare_auto` tactics. An asymmetric branch in a relational proof produces
  a unary goal. The guard proof therefore uses `hoare_auto`.
* The reductions use `with glob RA` where oracle premises quantify over
  the adversary's region. Four auxiliary equalities in `SpreadBound` and
  `CCAPre` use the module declaration alone. This avoids inferring
  an extra region parameter in those statements.
* The global names generated for concrete modules replace the old
  per-procedure footprint bounds. Two hybrid estimates take their existing
  exclusion of `HybOrcl.l` and `HybOrcl.l0` as an instance argument.
* `fresh_slots` chooses the four local MLWE variables after fixing the
  finite adversary region. Neither a fresh name nor a finiteness proof is
  required from the caller of the security theorem.

## Missing caller frame on a single-entry abstract call

The first occurrence is [corr_generalize](MLKEM/Security/Specification/FO_TT/Correctness/CorrectnessLog.lean),
corresponding to [FO_TT.ec lines 275–294](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L275-L294).
The adversary cannot access `CO1.pk` or `CO1.sk`, and the oracle does not
write either variable. The equivalence after the call still needs both
values. With the EasyCrypt invariant, the prefix goal quantifies over
new memories without relating those fields to the pre-call memories.

In Gaudí's `Logic/ECCallUpto.lean`, `equivCallInvAndCore` selects
`prhlStmt_seq_call` for the single-entry case with implicit adversary
globals. When the invariant names the adversary's globals explicitly,
the region rule invokes `seqCallTactic` in `Logic/ECCallAbstract.lean`.
For a record accessor that path retains the caller's frame. This concerns
tactic selection. The example gives no evidence of an unsound proof rule.

### Reproduction

Save this example as `.work/CallFrame.lean` and run
`lake env lean .work/CallFrame.lean` after building the imports.

```lean
import GaudisCrypt.Syntax.Syntax
import GaudisCrypt.Logic.ECProcInv
import GaudisCrypt.Logic.ECAutoStrict
import GaudisCrypt.Logic.ECProgress

namespace CheckFrame
open GaudisCrypt GaudisCrypt.EC
set_option ec.strict true

global_var saved : Bool
global_var count : ℤ

moduletype Oracle {
  proc get () → Bool;
}
moduletype Client {
  proc run () → Bool;
}
module O : Oracle {
  proc get () : Bool {
    count <- $count + 1;
    return true
  };
}
abbrev Adv := Oracle →ₘ Client
module Game using (A : Adv) {
  proc main () : Bool {
    var r : Bool;
    saved <- true;
    r <- call A(O).run ();
    return $r
  };
}

section
declare module A <: Adv {-saved, -count}

example : equiv[ Game(A).main ~ Game(A).main :
    ={glob A, count} ∧ 0 ≤ §count{2} ==> ={res, count} ∧ §saved{2} = true ] := by
  equiv_proc
  equiv_call (_ : ={count} ∧ 0 ≤ §count{2})
  · equiv_proc; equiv_auto; ec_progress
  trace_state
  equiv_auto; ec_progress

end
end CheckFrame
```

With the displayed call, the remaining goal is `v = true` for an
unconstrained Boolean. Replacing just the call invariant with
`={glob A, count} ∧ 0 ≤ §count{2}` makes the example pass. The trace now
contains `saved.get g₂ = §saved{2}`, and the same automation finishes.
Both runs use the same adversary, oracle and theorem statement.

## Collision between inferred module types

Building `MLKEM.Security.Specification.FO_TT.Validity.Validity` imports
`ValidityGames` and `Correctness.LazyOracle` in the same Lean environment.
Both files independently generated `FO_TT.instIsModuleModuleType_1`.
Imports therefore failed even though each file compiled separately.
Gaudí's `Syntax/ModuleSyntax.lean` uses Lean's `mkInstanceName` for the
`IsModule` instances. The generated names for nested inferred types can
coincide when the files share a namespace.

Giving `DC0` the named interface `CorrectnessTest` resolves this pair.
Its only procedure is still the same alias, with no change to the games.
The same collision occurred between the CPA and noise games in MLWE.
`Game2` now names its one-procedure interface `CPAExperiment`.

## Modules with section parameters in regions

In `FO_TT.Validity.CiphertextHybrid`, replacing `RA ∪ globalsOfModule G0`
with `by ec_region RA, G0` at the application of `Hybrid_restr` reports that
`G0` mentions no global variable. The remaining obligation is
`Module.ECGlob G0 RA`, which fails. In `Logic/DeclareModule.lean`,
`restrictionTerm` tests the type of the constant before applying section
parameters. The explicit union checks the applied module and retains
the adversary's full declared region for callbacks.

## Recovery oracle arguments

[FO_TT.ec lines 863, 879 and 1752](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L863)
uses `A(CountH(RO.RO), CountO(O_AdvOW))`. In `ValidityGames.lean` spelling
these arguments directly inside `AdvOW` and `AdvOW_query` leaves an
equality involving `ModuleExpression.substituteSimultaneously` and
`reduce` unsolved when Gaudí generates the module. Lean abbreviations
give the same error. The two ordinary definitions `AdvH` and `AdvV` are
the applications themselves. The earlier records of procedure aliases
are provably equal to these applications but hide the globals of the
instantiated `CountH.get` from the restriction solver.

## Order of the framing tactics

In `FO_TT.Reencryption.ReencryptOracle`, apply `ec_globs` immediately
after `equiv_ecall` and before `equiv_auto`. It expresses agreement on
the framed region as agreement on the module. After abstraction the
two getters have separate binders, which leaves an unprovable equality.
The same order works for `equiv_call G1_G2_dec` and
`equiv_call G1_G2_get` in the FO_UU simulation. This needs no extra
framing lemma.

## Separation of two oracle clones

In `FO_UU.Oracles.EagerBound.uu_goal_eager`, a direct `fp_disjoint` for
`Module.Declared DG1` fails to synthesize `VariableName.NameNe` between
the `RO2.RO.m` in the generated globals lemma and `RO1.RO.m`. The
generated name has a common prefix followed by `ClonePath.sub` with
a variable clone name. The fallback in `RestrictionSolver.ne` compares
closed names only. In `FO_MLKEM.ParametricCCA.go_parametric`, the same
failure appears as a missing restriction for the distinguisher.

[Regions](MLKEM/Security/Specification/FO_UU/Oracles/Regions.lean)
uses Gaudí’s `Module.ECGlob` and `RestrictedRegion` to check a reduction
against a region written with the clone aliases. The two obligations
are inclusion and disjointness. Both default to `fp_disjoint`, which
works on finite sets of variable names here. The eager comparisons
share one separation proof for three reductions. The seven generator
trials likewise share a single separation proof, `trial_noise`.

In [ParametricCCA](MLKEM/Security/Specification/FO_MLKEM/ParametricCCA.lean)
the two procedure aliases supply `globals_subset` lemmas. Each bound
names the other oracle’s table, the challenge variables and the adversary’s
globals. Gaudí uses the bounds automatically in both `RO_LRO_D` applications.

## Hybrid events

[HybridShift](MLKEM/Security/Specification/Probability/HybridShift.lean)
observes `(glob A).pair (glob Ob)`. The event receives that pair, the
number of calls and the result. The type of its first argument changed
in `WLR_shift`, `WL0_GLA`, `WRq_GRA`, `Hybrid0`, `game_mean` and
`Hybrid_restr`. The client in `CiphertextHybrid` still uses the event
`fun _ _ r => r`.

In a separate Lean check I recovered the six previous signatures on
the new Gaudí pin. Given an old event, define an event on a pair of
globals by asking whether some memory with that pair satisfies the old
event at the same count and result. Two such memories agree on both
modules, hence on the old observation. The predicates therefore coincide
on every run. Lean derived all six previous statements using only
`propext`, `Classical.choice` and `Quot.sound`. This is a one-way check.
It does not assume that every declared global was accessed.

## Generated global sets

Gaudí warns that it could not declare two optional equalities,
`AdvCorr.globals_eq` in [ReencryptLog](MLKEM/Security/Specification/FO_TT/Reencryption/ReencryptLog.lean)
and `BUUOWMod.globals_eq` in [OnlineGame](MLKEM/Security/Specification/FO_UU/Online/OnlineGame.lean).
The reductions need upper bounds on these sets. Lean checks the bounds at
the applications in [Conclusion](MLKEM/Security/Specification/FO_TT/Conclusion.lean)
and [CCARecovery](MLKEM/Security/Specification/FO_UU/CCA/CCARecovery.lean).
Neither equality is assumed.

## Restrictions at a clone boundary

At the applications of `T.AdvCorr` and `T.correctness` in
[CCARecovery](MLKEM/Security/Specification/FO_UU/CCA/CCARecovery.lean),
instance search can time out on the two spellings of a cloned name.
`RecoveryAdversary` applies `T.AdvCorr` with its restriction argument
proved by `fp_disjoint`. The two correctness proofs use
`declared_of_region (RA ∪ corrGlobals)` for that argument.
These applications supply proofs of the original exclusions at the point
of use.

In [TransformSecurity](MLKEM/Security/Specification/FO_MLKEM/TransformSecurity.lean)
the adapter has a declaration and a region. Registering both as instances
before the three smaller games caused typeclass search to time out.
Registering the declaration first lets Gaudí infer the restrictions for
`D B1x2`, `BUUC B1x2` and `BUUCI B1x2`. The recovery game then gets
the region instances as well. This works at the existing heartbeat limit
with the standard instance priorities.

The two clients in [Probe](MLKEM/Security/Specification/Probe.lean)
apply the security statement using Gaudí’s module binder syntax. It
checks all five obligations at each call for the supplied region.

Two restrictions named `hT` can also interfere with automatic application
of section arguments. In `CCAConclusion` the full exclusion list is named
`hFull`. The correctness estimate uses its smaller projection, and
`recovery_buuowmod` receives the full list.

## Framing the trial across the PRF sampler

In [MLKEMGeneratorBounds](MLKEM/Security/Specification/Instantiation/Generators/MLKEMGeneratorBounds.lean),
`hs_real` calls the PRF sampler twice. With two applications of
`equiv_call (sampler_direct …)` the second tactic needs to retain
the trial globals and sees the PRF key in the postcondition. It exceeded
850,000 heartbeats with the default frame selection. Disabling
`ec.frameWrites` also timed out in a separate test. In the shorter
`trial_vec` proof, `equiv_conseq_frame (sampler_direct s hs)` exceeded
the default 200,000 heartbeats.

`trial_vec` uses Gaudí's `prhlProc_conseq_frame` with
`Module.Proc.frame_module_glob T` on both sides. The sampler judgment already
relates the keys. The explicit frame adds only `glob T`. The game proofs
apply this complete judgment with `equiv_call_frameless`. The RF branch
uses `equiv_call` followed by `ec_globs`. This replaces the previous
project-specific `trial_call` and `fp_sampler` tactics.

## Reading the assumption comparison

The two versions of Gaudí interpret module restrictions differently.
On the old pin, `Module.Declared` required a finitely supported footprint
disjoint from the excluded slots. The new pin uses disjointness of
declared variable names. `Module.Declared.finite` and
`Module.Declared.le_compl` prove the corresponding footprint facts.
`with glob RA` now supplies a finite set containing the declared globals.
The explicit regions in this port retain the exclusion lists and are
checked by Lean.

This comparison concerns the EasyCrypt restrictions and the hypotheses
of the ML-KEM theorems. It does not show that the two Gaudí module
models admit exactly the same Lean values. In particular, declaring an
excluded global without accessing it can fail the new syntactic check.

## Verification method

The baseline was taken on the port branch before changing the dependency.
Both builds use the three existing `Audit.lean` files unchanged. For the
comparison, load `MLKEM`, then run `#check @name` and `#print axioms name`
for each audited declaration in its original namespace. Compare axiom
sets by fully qualified declaration name. This catches changes even within
an audit's allowlist.

The definition check uses `#print` with `pp.fullNames` enabled and
`pp.proofs` disabled. Compare the concrete security statement, premises,
bound and parameters directly. For `Formosa.Private`, `FO_UU.Applies` and
`FO_UU.AdversaryState`, also account for the region type, the name of the
restriction predicate, singletons of variable names and finite unions.
The source comparison checks the explicit module exclusion lists and
the written hypotheses independently of the pretty printer.

## Results on the port branch

* All 361 declarations have the same axiom set as at `67cadeb`. Five
  use no axioms, 320 use a subset of `propext`, `Quot.sound` and
  `Classical.choice`, and the same 36 also use
  `Aeneas.Std.core.fmt.Formatter`. None uses `sorryAx`. The build still
  replays warnings about `sorry` in Aeneas and Gaudí dependencies.
* The printed definitions of `Formosa.Secure`, `Formosa.Premises`,
  `Formosa.bound` and `Formosa.parameters` match the baseline after
  whitespace normalization. The other three definitions listed above
  match after translating regions. The port introduces no new excluded
  names in the audited security results. The query bounds and the
  distribution, countability and losslessness assumptions are unchanged.
* Of the 361 signatures, 200 print identically. The rest were reviewed
  against the source, accounting for region notation, inferred binder
  names, procedure projections, the `RecoveryAdversary` abbreviation,
  the hybrid events, the hybrid instance argument and the finite-region
  version of `fresh_slots`. The scope of the comparison is explained above.
* The fidelity check against the pinned libjade checkout reports 123
  direct proofs, 12 related links, 91 of 91 clean judgments and 106
  auxiliary theorems. The Gaudí tactic checker, `tests/Lossless.lean`
  and all 112 Keccak comparisons with Python's `hashlib` passed.
* The Nix formalization derivation evaluated offline. Lake resolved
  both the pinned Gaudí package and local SymCrypt override using
  the paths in the Nix configuration. This check did not build the
  full Nix derivation.

### Footprint cleanup

* Only the six hybrid event signatures changed among the 361 audited
  declarations. All seven printed definitions match the first port.
  An additional axiom check on the region helpers, the two distinguisher
  bounds, the adapter declaration, the hybrid view, the sampler frame and
  both probes found only standard Lean axioms.
* No ML-KEM Lean file uses explicit footprint terms. The number of
  `fp_disjoint` calls fell from 84 to 36. Gaudí still uses this tactic
  for module restrictions and sets of global variable names. The 22
  applications of `Disjoint.mono_left` became one in `declared_of_region`.
* A focused restriction test accepts a module reading a public bit when
  the private bit is excluded. It rejects a bound missing the public bit
  and a restriction excluding the bit the module reads.

### Elapsed times

Measurements use the real time from `/usr/bin/time -p`. The cached builds
and kernel replays used two Lean threads. Incremental builds used six.
These builds reuse dependencies and rebuild different sets of modules,
so the times do not establish a performance change.

| Check | Main (s) | First port (s) | After cleanup (s) |
| --- | ---: | ---: | ---: |
| Cached `lake build` | 2.77 | 1.11 | 1.16 |
| Signature and axiom comparison input | 4.83 | 4.20 | 4.39 |
| Final incremental `lake build MLKEM` | — | 948.69 | 297.35 |
| Derive the six earlier hybrid statements | — | — | 2.38 |
| Positive and negative restriction tests | — | — | 2.08 |
| `lake env lean tests/Lossless.lean` | — | 2.49 | 2.55 |
| `python3 tests/keccak.py` | — | 7.04 | 7.21 |
| `lake env leanchecker -v MLKEM` | — | 324.66 | 356.24 |

The first port rebuilt 101 modules. During footprint cleanup a partial build
rebuilt 113 modules in 1,022.36 seconds before I restarted it to check
the simplified adapter with standard instance priorities. The final
build rebuilt 44 modules and completed all 3,359 jobs. The final kernel
replay covers the 333 Lean files under `MLKEM/` and the root module.

## Sharing the theory parameters, premises and hash proof

The [boilerplate map](BOILERPLATE.md#what-changed-after-the-survey)
links the two scoped commands and seven premise macros to their uses.
Expanding 99 variable blocks and 87 premises reproduced their previous
text up to whitespace. All 141 module declarations retained their
exclusions. The other four variable blocks have different parameters.

[CombinedCount](MLKEM/Security/Specification/FO_MLKEM/CombinedCount.lean#L28-L38)
now proves losslessness of the counted hash from the same two getter
premises used inside `B1x2_ll`. The [five MLWE proofs](MLKEM/Security/Specification/MLWE/Reductions/MLWELossless.lean#L30-L67)
apply this lemma before opening the instantiated getter procedures.
The private `paired_get_ll` is no longer needed. Each proof runs under
a limit of two million heartbeats, down from 4.8 million.

### Checks against the preceding port

* All 361 printed signatures and seven printed definitions match the
  port after footprint cleanup. All 361 axiom sets match both that port
  and main. The new `counted_hash_ll`, `B1x2_ll` and the five reduction
  lemmas use only `propext`, `Classical.choice` and `Quot.sound`.
* As an additional diagnostic, I compared type and binder fingerprints
  for 21,024 named specification declarations, excluding internal and
  macro-scoped names. All binder lists matched. The 14 raw type differences
  were generated `procedure.apply_simp` lemmas. Replaying the previous
  files reproduced the original fingerprints. Replacing references to
  private proof constants by their propositions for comparison gave equal
  fingerprints for all 14. Lean had renumbered private simplification proofs.
* The 28 additional names in that scan comprise the counted hash lemma
  and 27 syntax declarations, clone aliases and generated equations.
  All 27 have empty axiom sets.
* The libjade comparison reports 123 direct proofs, 12 related links,
  91 of 91 clean judgments and 107 auxiliary theorems. The extra theorem
  is the shared hash proof. The canonical tactic check, hybrid derivations,
  positive and negative restriction cases, losslessness tests and all
  112 Keccak comparisons passed.

### Build measurements for the shared declarations

| Check | Seconds |
| --- | ---: |
| `lake build MLKEM.Security.Specification.FO_TT.Tight` (46 modules rebuilt) | 371.09 |
| Subsequent `lake build MLKEM` (96 modules rebuilt, 3,359 jobs) | 807.23 |
| Cached `lake build` | 1.31 |
| Printed signature and axiom comparison input | 4.70 |
| Derive the six earlier hybrid statements | 2.57 |
| Positive and negative restriction tests | 2.19 |
| `lake env lean tests/Lossless.lean` | 2.75 |
| `python3 tests/keccak.py` | 7.86 |
| `lake env leanchecker -v MLKEM` (334 modules) | 372.06 |

The first two incremental builds used eight threads before the change to
two threads for verification. Lake reported 72 seconds for `MLWELossless`
in the second build and 176 seconds in the earlier six-thread build.
These timings differ in concurrency and background load. The follow-up
six-thread comparison was stopped to conserve memory. See the [earlier
heartbeat measurements](BOILERPLATE.md#five-losslessness-proofs) for
the work inside the proofs.

The kernel replay ran with `LEAN_NUM_THREADS=2`. The process reached
12.66 GiB of resident memory. Measurements every three seconds over the
last four minutes of replay showed at least 10.04 GiB of system memory
available. Swap use increased during that interval. Keep other builds
and timing runs separate from kernel replay on this machine.
