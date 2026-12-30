# IND-CCA transfer to portable libcrux

**The default build checks the source proofs and the portable Rust
corollaries for ML-KEM-768 and ML-KEM-1024.** Both stages use the
[common IND-CCA bound](#source-contract) in the random oracle model.

## Review the implementation bound

Start in [RustSecurity.lean](RustSecurity.lean). Each theorem gives the adversary
`A`, its state `RA`, the initial memory `m`, the hash-query budget `qHK` and the
portable implementation `impl`. The bound is conditional on the displayed
probability estimates and adversary restrictions.

| Variant | Adversary and implementation | Query and probability assumptions | Final IND-CCA inequality | Extracted functions |
| --- | --- | --- | --- | --- |
| ML-KEM-768 | [Statement](RustSecurity.lean#L56-L77) | [Premises](RustSecurity.lean#L78-L96) | [Bound](RustSecurity.lean#L98-L112) | [Portable API](../../Equivalence/Statements/Wire.lean#L50-L62) |
| ML-KEM-1024 | [Statement](RustSecurity.lean#L133-L154) | [Premises](RustSecurity.lean#L155-L173) | [Bound](RustSecurity.lean#L175-L189) | [Portable API](../../Equivalence/Statements/Wire.lean#L63-L75) |

The [challenge game](../Specification/Games/KEM_ROM.lean#L68-L81) gives
[`A.guess`](../Specification/Games/KEM.lean#L46-L48) a public key, a ciphertext and
either the encapsulated key or an independent random key. The adversary wins
when it guesses which key it received. It can query the shared random oracle and
the [decapsulation oracle](../Specification/Games/KEM_ROM.lean#L57-L66), which refuses
the challenge ciphertext. The left side measures how far its win probability is
from one half.

| What to inspect | Definitions |
| --- | --- |
| Which code runs in the game? | [Seed sampling and checks](../Specification/Experiments/Games.lean#L78-L105), [Rust operations](Refinement/Operations.lean#L54-L63), [extracted 768](../../Models/Libcrux/Portable.lean#L9494-L9536) and [1024](../../Models/Libcrux/Portable.lean#L9370-L9412) |
| Where does the random oracle enter? | [Query construction](Refinement/Queries.lean#L37-L50), [use of the oracle reply](Refinement/Operations.lean#L17-L25) and [replacement of G](Refinement/RustHash.lean#L17-L33) |
| What state can the adversary access? | [Separation from the games and reductions](../Specification/FO_MLKEM/TransformSecurity.lean#L36-L41), [UU and TT globals](../Specification/FO_UU/CCA/Restrictions.lean) and [a stateful example](../Specification/Probe.lean#L48-L80) |
| How does `A` determine the reductions? | [ROWq](../Specification/Instantiation/Generators/MLWETrialSeparation.lean#L21-L22), [the other six reductions](../Specification/MLWE/Reductions/MLWEAdversaries.lean#L32-L41) and [the CPA and correctness trials](../Specification/Experiments/Generators.lean#L22-L42) |
| What are the assumed bounds? | [Noise failure](../Specification/Experiments/Challenges.lean#L89-L100) and [three distinguishing experiments](../Specification/Experiments/Generators.lean#L73-L111) for each of [seven trials](RustSecurity.lean#L94-L96) |
| What else appears on the right? | [Four hashed-MLWE gaps](../Specification/Experiments/Challenges.lean#L103-L152), the [rejection PRF distinguisher](../Specification/FO_MLKEM/TransformSecurity.lean#L79) and the [query-dependent term](#source-contract) |

[The probability equality](RustSecurity.lean#L28-L35) shows exactly what the transfer
preserves. Lean also recovers the compact statements for [768](RustSecurity.lean#L119-L125)
and [1024](RustSecurity.lean#L196-L202) from the expanded ones. The IND-CCA result
models `G` in encapsulation and decapsulation as a shared random oracle.
[Replaying deterministic SHA3-512](Refinement/Replay.lean) establishes functional agreement.

## Compact results

The [concrete results](Concrete.lean) use `MLKEM.Models.Gaudi.FIPS202.keccak` and
the generic results accept any `Keccak` instance.

| Claim after opening `MLKEM.Security` and `MLKEM.Security.Libcrux` | Status |
| --- | --- |
| [`Specification.Concrete.matrixTotal`](../Specification/Concrete.lean) | Proved for all parameters and either matrix orientation |
| [`Specification.Concrete.mlkem768_secure`, `Specification.Concrete.mlkem1024_secure`](../Specification/Concrete.lean) | Proved with the premises inside `Secure` |
| [`Concrete.libcrux768_secure`, `Concrete.libcrux1024_secure`](Concrete.lean) | Proved with the premises inside `Secure` using the [portable hash proof](../../Equivalence/Libcrux/Keccak/KeccakSponge.lean) |
| [`scheme_eq`](Refinement/Replay.lean) and [`cca_win_eq`](Refinement/Operations.lean) | Proved under hash agreement and matrix termination, independently of any IND-CCA bound |
| [`libcrux768_of_spec`, `libcrux1024_of_spec`](Refinement/FromSpec.lean#L17-L25) | Proved under those assumptions and the corresponding specification bound |
| [`Specification.Formosa.mlkem768_secure`, `Specification.Formosa.mlkem1024_secure`](../Specification/MLKEMSecurity.lean) | Proved under matrix termination with the adversary and primitive hypotheses in `Secure` |
| [`libcrux768_secure`, `libcrux1024_secure`](Conditional.lean) | Proved under the same conditions and hash agreement |

The [preliminary bound](../Specification/MLKEMSecurityPre.lean) uses seven
pairs of generator inequalities. The [full proof](../Specification/MLKEMSecurity.lean)
discharges them with the 21 primitive bounds below. It chooses
[fresh slots](../Specification/Instantiation/MLWEFresh.lean) for the temporary coin and noise
values after fixing the adversary, preserving the original contract.

The source statements use a Lean transcription of Formosa's games. Lean
does not check the translation from EasyCrypt. The two source files at
revision `519f154` agree after renaming the parameter set. ML-KEM-512 has
η₁ = 3 and needs a different generator argument. The general scheme
equality covers all three variants.

## Proof directories

- [Experiments](../Specification/Experiments/) defines the games, challenges, generator trials and
  reductions used by [Statements.lean](../Specification/Statements.lean). [Probe.lean](../Specification/Probe.lean)
  checks the statement on two example adversaries.
- [Refinement](Refinement/) follows the extracted hash calls through encapsulation and
  decapsulation. [Operations.lean](Refinement/Operations.lean) proves equality of the
  CCA games. [Replay.lean](Refinement/Replay.lean) recovers the deterministic calls.
- [FromSpec.lean](Refinement/FromSpec.lean) transfers the source bound.
  [Conditional.lean](Conditional.lean) supplies the source proofs, and
  [Concrete.lean](Concrete.lean) specializes the result to the executable hashes.

## How to check the boundary

```sh
lake build
python3 tests/keccak.py
lake env leanchecker -v MLKEM.Equivalence
lake env leanchecker -v MLKEM.Models
lake env leanchecker -v MLKEM.Security.Specification
lake env leanchecker -v MLKEM.Security.Libcrux
```

The Python test compares the four Lean hash functions with `hashlib` at
block boundaries and on the 34-byte matrix input. It runs separately from
the proofs. Kernel replay checks the proof terms. The [specification](../Specification/Audit.lean)
and [libcrux](Audit.lean) audits reject `sorryAx` and unexpected axioms. The two source proofs use only
`propext`, `Classical.choice` and `Quot.sound`. The Rust proofs also
use the Aeneas formatter as their only additional axiom.

```lean
import MLKEM
open MLKEM.Security.Libcrux
open MLKEM.Security

#print axioms MLKEM.Equivalence.Libcrux.SHA3.hashAgreement
#print axioms Specification.Concrete.matrixTotal
#print axioms rust_cca_probability_eq
#check Concrete.libcrux768_secure_expanded
#check Concrete.libcrux1024_secure_expanded
#print axioms Concrete.libcrux768_secure
#print axioms Concrete.libcrux1024_secure
#check Concrete.libcrux768_correctness
#check Concrete.libcrux1024_correctness
#check @Specification.Concrete.mlkem768_secure
#check @Specification.Concrete.mlkem1024_secure
#check @Concrete.libcrux768_secure
#check @Concrete.libcrux1024_secure
#print Specification.Formosa.Secure
#print Specification.Formosa.bound
#print axioms Specification.Formosa.mlkem768_secure
#print axioms Specification.Formosa.mlkem1024_secure
#print axioms libcrux768_of_spec
#print axioms libcrux1024_of_spec
#print axioms libcrux768_secure
#print axioms libcrux1024_secure
```

## Source contract

For line-by-line review, open [Security768.lean](../Specification/Security768.lean#L14)
or [Security1024.lean](../Specification/Security1024.lean#L14). Both state the
specification bound with the probabilities and query restrictions expanded.
The [Rust statements](#review-the-implementation-bound) use the same bound
with matrix termination and hash agreement proved. The Rust presentation
groups the three generator gaps by trial. [Split.premises_iff](../Specification/Instantiation/Premises/SplitPremises.lean)
relates these groups to the individual experiments in the source statements.

[Statements.lean](../Specification/Statements.lean) implements the common statement of
[Security768.ec](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/Security768.ec#L54-L148)
and [Security1024.ec](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/Security1024.ec#L54-L148).
For each admissible adversary and initial memory, `Secure impl` bounds
`|Pr[CCA wins] − 1/2|`. Let `q` be the hash-query budget, `g = hsadv + 2·prfadv`,
and `M(B)` the sum of the two absolute hashed-MLWE gaps for reduction `B`.
The right-hand side is

```text
2 · (M(ROWLq) + g) + 2 · (M(RIND) + g)
+ (3 · (2q + 3) + 1) · (failprob + g)
+ |Pr[J real] − Pr[J random]|
+ 2 · (2q + 2) · 2⁻²⁵⁶
```

* [Reductions.lean](../Specification/Experiments/Reductions.lean) constructs the adversaries from the
  same CCA adversary with the existing FO reductions. `Applies` requires
  separation from private state, a Hoare bound on counted hash queries,
  and termination given lossless oracles. `Private` covers the specification
  and noise oracles. The six query equalities are solved by substitution.
  We require `2q + 2 < 2²⁵⁶ − 1`. The unused FO parameter `qD` is set to zero.
  This imposes no zero-query restriction on decapsulation.
* [Challenges.lean](../Specification/Experiments/Challenges.lean) defines the four MLWE gaps and
  `CorrectnessBound`. It uses coefficient vectors and negacyclic
  multiplication, with inverse NTT on the sampled matrix. We use CBD(2)
  on uniform bytes for the short distribution. The remaining noise event
  uses threshold 831 minus 104 for 768 or 52 for 1024.
* [Generators.lean](../Specification/Experiments/Generators.lean) groups the 21 premises by trial.
  Each of five correctness and two CPA reductions needs a key-generation
  PRG bound, a key-generation noise PRF bound and an encryption noise PRF
  bound. We pass the two coin triples as local inputs to `DC` or `D`
  in place of EasyCrypt's private globals. [Split.premises_iff](../Specification/Instantiation/Premises/SplitPremises.lean)
  proves equivalence to the separate experiments used in the expanded
  statements, including all 21 bounds. We retain the `ROWq` premises
  even though its gap drops out of the conclusion.
* [Probe.lean](../Specification/Probe.lean) checks two one-query adversaries. The first
  compares the challenge key with the oracle reply. The second reads and
  updates a private bit tracking the parity of matches. Gaudi verifies the
  query count, losslessness and separation from game and oracle state for
  both. The existence of simultaneous upper bounds gives no estimate of
  their size.

## What executes in the game

[Games.lean](../Specification/Experiments/Games.lean) samples independent uniform 32-byte seeds `d,z`
for key generation and `m` for encapsulation. It uses the shared lazy
oracle in the [CCA game](../Specification/Games/KEM_ROM.lean), which blocks the
challenge ciphertext. Key checks guard the two operations. The game
keeps the original key-generation hash, public-key hash, noise functions
and rejection function J.

[RustHash.lean](Refinement/RustHash.lean) uses the hash dictionary in the Aeneas
extraction. Only `G` in encapsulation and decapsulation is replaced.
[Queries.lean](Refinement/Queries.lean) computes the query with the extracted code.
The game obtains a single reply for `(m, H(pk))` or the decrypted message
and stored digest. The adapter runs the extracted function with a handler
that accepts only the exact packed query. This repeats pure computations,
with one external oracle call. The [encapsulation](Refinement/Encapsulation.lean) and
[decapsulation](Refinement/Decapsulation.lean) proofs cover every reply. The
[refinement](Refinement/Operations.lean) uses the wire bijections and proves success
before removing the Aeneas result tag. Equality of the operation records
then rewrites the entire Gaudi game, preserving the adversary, memory
and right-hand side.

[Replay.lean](Refinement/Replay.lean) proves that supplying the deterministic SHA3-512
answer reproduces the original portable calls, including divergence.
**The IND-CCA transfer is in the random oracle model.** Replacing that
oracle with deterministic SHA3-512 in a security claim requires a separate
argument. The extraction does not establish RNG quality or side-channel security.

[HashAgreement](../../Equivalence/Statements/Hashes.lean) relates the extracted Rust hashes
to the supplied Keccak implementation. [The proof](../../Equivalence/Libcrux/Keccak/KeccakSponge.lean)
for the FIPS 202 instance covers both one-shot and incremental calls.
Generic results require `MatrixTotal`
because an arbitrary instance can reject forever. The totalized source
operations use defaults if matrix sampling diverges.

[Concrete.lean](../Specification/Concrete.lean) proves `Sampling.ShakeFacts` for the
[executable model](../../Models/Gaudi/Keccak.lean) using [injectivity](../../Models/Gaudi/KeccakPermutation.lean)
and [padding](../../Models/Gaudi/KeccakPadding.lean). [Termination.lean](../Specification/Termination.lean)
uses the return to the padded state to obtain an accepted candidate,
ruling out the default branch. See the [proof notes](../Specification/PLAN.md#matrix-termination)
for the correspondence to Formosa.

## Correctness and deterministic procedures

[MLKEMCorrectness.lean](../Specification/MLKEMCorrectness.lean) proves
`mlkem_spec_correctness_pre` and `mlkem_spec_correctness`. The latter
uses the three separate generator bounds for the correctness adversary.
[The specification bounds](../Specification/Concrete.lean) and their
[transfer to Rust](Correctness.lean) cover 768 and 1024. With base failure bound `f`, the shared random oracle game has
failure probability at most `f + hs + 2 * prf`. The concrete Rust proofs supply
both hash agreement and matrix termination.

[Bridges.lean](Refinement/Bridges.lean) proves `kg_bridge`, `enc_bridge` and
`dec_bridge`. For fixed coins and the deterministic reply they identify
the source operations with the imperative Gaudi programs, including key
checks. The bridges require matrix termination, available as
`Specification.Concrete.matrixTotal`. They do not replace the oracle in the security game.
