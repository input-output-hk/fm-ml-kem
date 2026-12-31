# IND-CCA adversary and oracle audit

I found no change to the final ML-KEM-768 or ML-KEM-1024 bound, query
budget, oracle access or termination premises in the comparison between
the Lean port on Gaudí `98ff6bf` and [libjade 519f154](https://github.com/formosa-crypto/formosa-libjade/tree/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem).
The main qualification is private state. EasyCrypt hides five TT variables
by scope. Lean gives them names and reserves them explicitly. A general
proof translating every EasyCrypt adversary into a Lean module with
fresh private names remains open.

On Gaudí `5252fce` with Lean 4.37.1, the [security audit](GAUDI_PORT.md#security-statements-and-axioms)
again found the same final statements and axiom sets. The six restriction
sets and four Lean interface checks passed. EasyCrypt accepted both
directions for the six public interfaces and seven counting oracle
binders. The scope differences described below remain.

See the [statement comparison](MLKEM/Security/Specification/README.md#statement-review-for-768-and-1024)
for the expanded inequalities.

## Does the choice of RA rule out adversaries?

[SecurityAdmissibility.lean](tests/SecurityAdmissibility.lean) checks four
facts about the actual Lean definitions.

* `oracle_region` proves that choosing `Z = Module.varset RA` keeps
  the same excluded names in a counting or losslessness premise whenever
  `globalsOfModule A ⊆ RA`.
* `admits_iff_direct` proves that some region satisfies
  [AdversaryState](MLKEM/Security/Specification/FO_MLKEM/TransformSecurity.lean) and
  the private game restriction exactly when the globals of A are disjoint
  from the adapter, UU, TT and private game sets. One direction uses
  inclusion. The other chooses `RA = globalsOfModule A`. The repeated
  adapter condition follows from the same disjointness proof.
* `applies_iff_region` expands the pre-migration conditions and proves
  both implications for every RA. It includes the count and losslessness
  hypotheses and the continuation with all seven reductions.
* `applies_with_direct_exclusions` applies
  [Applies](MLKEM/Security/Specification/Experiments/Reductions.lean)
  with the count premise written `{-CountH.c_h,-A}` and the termination
  premise written `{-A}`. The resulting continuation has the original
  seven reductions and rejection distinguisher.

For a **fixed larger** RA, fewer oracles satisfy `{-RA}`, and more
disjointness is required of that region. The proof uses the exact choice
above. It makes no claim that arbitrary enlarged regions are interchangeable.

## Public exclusions

[The comparison test](tests/security_restrictions.py) reads the explicit sets checked by the Lean test,
maps public names into EasyCrypt and asks EasyCrypt to apply lemmas in both
directions. The original module exclusions must imply the mapped variable
exclusions. Conversely, the actual libjade theorem must accept a module
restricted only by the mapped names. Counts are distinct names within
each row. The sets overlap.

| EasyCrypt theorem | Public names | Lean declaration or check |
| --- | ---: | --- |
| `FO_MLKEM.conclusion_fo_mlkem` | 56 | [adapterState](MLKEM/Security/Specification/FO_MLKEM/TransformSecurity.lean) plus [uuState and ttState](MLKEM/Security/Specification/FO_UU/CCA/Restrictions.lean) |
| `FO_UU.conclusion` and `conclusion_cpa` | 50 each | [CCAConclusion](MLKEM/Security/Specification/FO_UU/CCAConclusion.lean) with ttState |
| `FO_TT.conclusion_cpa` | 33 | [Tight](MLKEM/Security/Specification/FO_TT/Tight.lean) and [CCARecovery](MLKEM/Security/Specification/FO_UU/CCA/CCARecovery.lean) |
| `FO_TT.correctness` | 8 | [Correctness](MLKEM/Security/Specification/FO_TT/Correctness/Correctness.lean) with the two tables and six CO1 variables |
| `MLWE_PKE_Hash.conclusion` | 73 | The 56 FO names plus 17 **EasyCrypt** variables in the two MLWE modules. The Lean representation is reviewed below. |

All rows passed both ways. Excluding `B1x2` covers the counter, the
correctness wrappers cover `CO1`, and the UU games cover `H1.bad`.
Omitting `CountH.c_h` from the mapped FO list made the real theorem
application fail as expected.

### Differences that matter when reading the declarations

* **TT section locals.** [FO_TT.ec](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/FO_TT.ec#L913-L1339)
  declares A before the local hybrid clone and modules. EasyCrypt rejected
  all five external references to `Hybrid0.Count.c`, `Hybrid0.HybOrcl.l`,
  `Hybrid0.HybOrcl.l0`, `Orclb1.bad` and `H_bad_.c`. Lean includes those
  five in ttState. A Lean module using one of these names fails the
  restriction even if it otherwise meets the public list.
* **Non-tight TT helper.** [FO_TT.conclusion](MLKEM/Security/Specification/FO_TT/Conclusion.lean)
  omits the five `OWL_CPA`, four `OWvsIND.Bowl` and one `BOWp` variable
  required by EasyCrypt's shared section. EasyCrypt rejects the shorter
  public list. This Lean helper thus allows more public state. The
  [joint use of both bounds](MLKEM/Security/Specification/FO_UU/CCA/CCARecovery.lean#L30-L83)
  retains all ten exclusions, as do the final theorems.
* **MLWE scratch state.** The six generator variables in
  `MLWE_PKE_Hash.ec` lines 216–222 form two triples in Lean.
  Of the eleven CB globals at lines 741–752, [CB](MLKEM/Security/Specification/MLWE/Correctness/MLWENoiseGames.lean)
  keeps `n1` and `n2`, uses locals for the sampled values, matrix and
  message, and drops unused `u` and `cu`. [MLWEConclusion](MLKEM/Security/Specification/MLWE/MLWEConclusion.lean)
  protects the four remaining slots. [fresh_slots](MLKEM/Security/Specification/Instantiation/MLWEFresh.lean)
  constructs them after fixing RA. The concrete theorem places no
  freshness obligation on the caller for these slots.
* **Generic type assumptions.** The generic Lean TT and UU proofs use
  countability for oracle and game types. These instances exist for the
  concrete finite ML-KEM types. [Concrete](MLKEM/Security/Specification/Concrete.lean)
  also proves matrix sampling termination for the concrete FIPS 202 instance.

## Oracle access and query accounting

The [KEM game](MLKEM/Security/Specification/Games/KEM_ROM.lean#L51-L81)
matches `KEM_ROM.ec` lines 209–247. A receives the public key, challenge
ciphertext and real or random key. It has `get` and `dec`. Only the game
initializes the oracle. Decrypting the challenge returns `None` before
calling the scheme. Other ciphertexts enter [scheme decapsulation](MLKEM/Security/Specification/Experiments/Games.lean#L78-L106),
which shares the hash oracle with encapsulation.

| Stage | Count from zero | Losslessness required of the supplied oracles |
| --- | --- | --- |
| [Single oracle](MLKEM/Security/Specification/Experiments/Reductions.lean) through FO_MLKEM | A's counted `get` calls ≤ qHK. No decapsulation limit. | `dec`, `get` |
| [UU](MLKEM/Security/Specification/FO_UU/Oracles/RejectionGames.lean#L49-L59) | Separate `get1` and `get2` counters ≤ qHT and qHU | `dec`, `get1`, `get2` |
| [TT recovery](MLKEM/Security/Specification/FO_TT/Validity/ValidityGames.lean#L56-L67) | `get`, `cvo`, `pco` counters ≤ qH, qV, qP | `cvo`, `pco`, `get` |
| [TT correctness](MLKEM/Security/Specification/FO_TT/FO_TT.lean#L204-L207) | `A(CO1(O)).find` leaves the counter ≤ qHC | `get` |

For direct counting, supplied oracles must avoid A and the counting wrapper.
The test checked all seven oracle binders in both directions in EasyCrypt.
For direct losslessness, the excluded state is A alone. The public Lean
statement also accepts a containing region RA. Inside the proof a wrapper
passes the caller's exclusions as a separate `Z : Module.Varset`. Both
kinds of oracle must avoid the wrapper and Z, even if the wrapper never
calls its argument. Only the counting oracle also avoids the counters.
The count and termination obligations for constructed reductions are proved
internally.

[CombinedHash](MLKEM/Security/Specification/FO_MLKEM/CombinedHash.lean)
caches the deterministic public-key hash. EasyCrypt stores the key and
recomputes its hash. Both consult the private table first. On a matching
digest, each forwards one call to each underlying oracle.
[CombinedCount](MLKEM/Security/Specification/FO_MLKEM/CombinedCount.lean)
bounds each counter separately by qHK. The adapter adds its table, cached
hash and counter to RA.

BUUC and BUUCI use the [shared simulation globals](MLKEM/Security/Specification/FO_UU/CCAPre.lean#L33-L39).
[BUUOWMod](MLKEM/Security/Specification/FO_UU/Online/OnlineGame.lean)
adds the match count and candidate message. Its validity oracle argument
is unused in both languages.
[Correctness counting](MLKEM/Security/Specification/FO_UU/CCA/CCACorrectnessCount.lean)
needs qHT + qHU + 2 for BUUC and qHT + qHU + 1 for BUUCI.
[Recovery counting](MLKEM/Security/Specification/FO_UU/CCA/CCARecoveryCount.lean)
needs qHT + qHU + 1 hash calls and zero validity calls.
[CCALossless](MLKEM/Security/Specification/FO_UU/CCA/CCALossless.lean)
supplies the respective termination proofs.

## Final statements and seven reductions

The test compares the outer EasyCrypt source lists at
`MLKEMSecurity.ec` lines 1536 and 1708 and in both parameter files.
The pre-theorem adds the two MLWE modules and the specification oracle
and CCA state. The final theorem also excludes the two noise oracles.
[Private](MLKEM/Security/Specification/Statements.lean#L75-L79) protects
the model table, secret key, challenge ciphertext, PRF key and RF table.

With `AK = B1x2(A)` and `W = BUUOWMod(AK)`, the [seven reductions](MLKEM/Security/Specification/MLWE/Reductions/MLWEAdversaries.lean)
match lines 36–52 of both parameter files. The first five use the
correctness trials DC and the last two use CPA trials D.

| Reduction | Construction with fixed scheme and oracle arguments suppressed |
| --- | --- |
| ROWq | BOWp applied to AdvOW_query(W) |
| ROW | BOWp applied to AdvOW(W) |
| RCorr | B applied to AdvCorr(W) |
| RCI | B applied to BUUCI(AK) |
| RC | B applied to BUUC(AK) |
| RIND | Bowl applied to BL(AdvOW(W)) |
| ROWLq | Bowl applied to AdvOWL_query(W) |

Each retains two key-generation and one encryption inequality, including
ROWq. [Split.premises_iff](MLKEM/Security/Specification/Instantiation/Premises/SplitPremises.lean)
relates these 21 inequalities and the failure premise to the compact Lean
contract. The rejection gap uses the same AK. The expanded
[768](MLKEM/Security/Specification/Security768.lean) and
[1024](MLKEM/Security/Specification/Security1024.lean) files each derive
the compact statement back from the expanded one.

For q = qHK ≥ 0, [parameters](MLKEM/Security/Specification/Statements.lean)
fixes qHT = qHU = q, qH = 2q + 1, qV = qP = 0 and qHC = 2q + 2.
The caller supplies qHC < 2²⁵⁶ − 1. The two MLWE terms still carry factor
2, the failure term carries 3(2q + 3) + 1, and the final two terms are the
absolute rejection PRF gap and 2(2q + 2) / 2²⁵⁶.

## Reproduce the checks

The Lean CI job checks the six sets and four interface properties after
`lake build`. To check the security specification alone, run

```sh
lake build MLKEM.Security.Specification.Audit
lake env lean tests/SecurityAdmissibility.lean
```

The comparison with libjade is a [manual check](VERIFICATION.md#manual-check-of-the-easycrypt-restrictions).
It requires EasyCrypt on `PATH` and the pinned libjade checkout.

```sh
python3 tests/security_restrictions.py .work/formosa-libjade
```

On Lean 4.37.1 the Lean check took 25.80 s using cached imports. The six set equalities
and four interface results passed. All ten axiom reports contained only
`propext`, `Classical.choice` and `Quot.sound`. The EasyCrypt check took
11.40 s using one prover.

The EasyCrypt test typechecks module applications against imported theories.
The outer specification lists are compared as source text. The game behavior,
name mapping, private storage changes and numerical terms were reviewed
against the source. These checks do not replay all libjade proofs or prove
semantic equivalence between the two languages.
