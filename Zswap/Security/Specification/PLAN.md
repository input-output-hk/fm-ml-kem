# ML-KEM security port and the hash model

## Proved in Lean

The [source contract](Statements.lean) and [Rust transfer](../Libcrux/README.md)
compose in the default build. The [termination proof](Concrete.lean)
discharges the matrix termination premise of the [generic source proofs](MLKEMSecurity.lean)
and [Rust corollaries](../Libcrux/Conditional.lean). [KeccakSponge.lean](../../Equivalence/Libcrux/Keccak/KeccakSponge.lean)
discharges hash agreement for the concrete Rust results. Both use the shared random oracle and the
adversary, failure and cryptographic assumptions in `Secure`.

| Step | Result |
| --- | --- |
| 1. Compose the generic reduction | [MLWE_PKE_Hash.conclusion](MLWE/MLWEConclusion.lean) discharges both CPA and all four correctness terms in [Formosa's conclusion](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/security/MLWE_PKE_Hash.ec#L928). |
| 2. Establish termination | [`Concrete.matrixTotal`](Concrete.lean) proves termination for both orientations and all three variants. |
| 3. Instantiate the polynomial and encoding operations | [The transform](Instantiation/MLWEInstantiation.lean) and [noise laws](Instantiation/MLWEThresholds.lean) give the [algebraic bound](Instantiation/MLWEAlgebraicCCA.lean). [The product laws](Instantiation/MLWEProductLaws.lean) and [couplings](Instantiation/MLWEChallengeGames.lean) identify the exact noise and MLWE terms. |
| 4. Prove the sampling laws and generator reductions | [CBD2Distribution](Instantiation/Generators/CBD2Distribution.lean), [MLKEMGeneratorBounds](Instantiation/Generators/MLKEMGeneratorBounds.lean) and [MLWETrials](Instantiation/Generators/MLWETrials.lean) prove the key-generation and encryption bounds from the seed hash and noise PRF assumptions. |
| 5. Connect the games and specialize | [The preliminary theorem](MLKEMSecurityPre.lean) connects the CCA games. [The full theorem](MLKEMSecurity.lean) discharges all seven generator pairs and specializes to [768](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/Security768.ec) and [1024](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/Security1024.ec). |

See [the port notes](README.md) for proof details and differences from
EasyCrypt. A separate extension would be needed for ML-KEM-512 with η₁ = 3.

## Matrix termination

[Concrete.lean](Concrete.lean) instantiates the argument of
[Correctness.ec](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec/properties/Correctness.ec#L782)
using [an executable SHAKE128 model](../../Models/Gaudi/Keccak.lean). Its first
squeeze permutes the padded state before reading the rate bytes.

- [KeccakPermutation.lean](../../Models/Gaudi/KeccakPermutation.lean) proves each step
  injective, following [Keccakf1600_Perm.ec](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/fips202/spec/properties/Keccakf1600_Perm.ec).
  EasyCrypt uses its circuit tactic for theta and chi. Lean doubles the
  recurrence on column parity differences six times to cancel the 64-bit
  rotation. It checks the resulting five-bit identity and a five-bit
  left inverse for chi by kernel reduction.
- [KeccakPadding.lean](../../Models/Gaudi/KeccakPadding.lean) bounds lane 4 after a
  34-byte input. Its upper bytes include the aligned zeros at offsets
  36–38 used in [Keccak1600_Orbit.ec](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/proofs/fips202/spec/properties/Keccak1600_Orbit.ec#L61).
- [Termination.lean](Termination.lean) uses periodicity on a
  finite state space. Each return to the padded state yields at least
  one accepted candidate. The proof needs no upper bound on the loop.

## Hash agreement and the security model

- [HashAgreement](../../Equivalence/Statements/Hashes.lean) is proved for the extracted
  SHA3-256, SHA3-512, SHAKE256 and incremental SHAKE128 interfaces.
- Keep the security model explicit. A bound for the deterministic SHA3-512
  call in place of the shared random oracle needs another argument.
  [Replay](../Libcrux/Refinement/Replay.lean) establishes functional agreement with
  the deterministic calls.

## Verification

Run `lake build`, `lake env leanchecker -v Zswap.Models.Gaudi`,
`lake env leanchecker -v Zswap.Security.Specification`,
`lake env leanchecker -v Zswap.Security.Libcrux` and `git diff --check`.
The [source](Audit.lean) and [transfer](../Libcrux/Audit.lean) audits
check the axiom dependencies of the final results.
