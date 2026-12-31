# FIPS 203 in Lean

[FIPS203.lean](FIPS203.lean) is the common functional specification for
ML-KEM-512, ML-KEM-768 and ML-KEM-1024. It imports only its own modules,
Lean's standard library and Mathlib. The hash primitives are parameters.
The executable tests and the concrete Rust theorem use the same
[FIPS 202 instance](MLKEM/Models/Gaudi/Keccak.lean).

The definitions come from this project's Lean model of
[Formosa's ML-KEM specification](https://github.com/formosa-crypto/formosa-libjade/tree/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec).
The old `Models.Functional` and `Models.Gaudi` names re-export those definitions.
There is one copy of the algorithms. No EasyCrypt process or result is needed
to build them.

## Correspondence with the standard

The reference for this comparison is [NIST FIPS 203, August 2024](https://doi.org/10.6028/NIST.FIPS.203).
The table records a manual comparison. Lean proves implementation agreement
with the definitions below. The comparison with the publication itself
remains a review step.

| FIPS 203 | Lean definition | Points to check |
| --- | --- | --- |
| §8, Tables 2–3 | [Parameters](FIPS203/Algebra.lean) and [byte types](FIPS203/Bytes.lean) | Three parameter sets. Fixed lengths exclude wrong-size inputs. |
| §4.1 | [Keccak and hash wrappers](FIPS203/Serialization.lean) | SHA3-256 for H, SHA3-512 for G, SHAKE256 for J and PRF, SHAKE128 for XOF. |
| §4.2.1, Algorithms 3–6 | [Serialization](FIPS203/Serialization.lean) and [rounding](FIPS203/Algebra.lean) | Bit conversions are fused into low-bit-first packing. Twelve-bit field decoding reduces modulo 3329. |
| §4.2.2, Algorithms 7–8 | [Sampling](FIPS203/Sampling.lean) and [primitives](FIPS203/Primitives.lean) | Process 56 triples per SHAKE128 block in order, retain the first 256 accepted coefficients. Each noise coefficient subtracts the second bit count from the first. |
| §4.3, Algorithms 9–12 | [Polynomial arithmetic](FIPS203/Algebra.lean) | Closed sums express the transforms. The [Rust proof](MLKEM/Equivalence/Libcrux/NTT/Forward/TransformMath.lean) relates a layered implementation to the forward sum. |
| §5, Algorithms 13–15 | [KPKE](FIPS203/MLKEM.lean) | Seed expansion includes the parameter byte. Matrix indices are reversed for key generation and transposed for encryption. Noise counters start at 0, k and, for encryption, 2k. |
| §6, Algorithm 16 | [keyGenInternal](FIPS203/Bytes.lean) | Given `d` and `z`, return the encapsulation key and the concatenation of PKE secret, encapsulation key, its hash and `z`. |
| §6, Algorithm 17 | [encapsInternal](FIPS203/Bytes.lean) | Given the encapsulation key and `m`, return the shared key first. The Rust adapter reverses the output pair. |
| §6, Algorithm 18 | [decapsInternal](FIPS203/Bytes.lean) | Use the stored digest for re-encryption. On a mismatch derive the returned key from `z` and the received ciphertext. |
| §§7.2–7.3 | [Key checks](FIPS203/Bytes.lean) | Test the public coefficients by decoding and re-encoding, and compare the stored digest with the hash of the embedded key. |

## What Lean proves

* All three byte encodings round-trip in both directions, including for
  malformed keys of the specified lengths.
* [`rustFIPS203`](MLKEM/Equivalence/Concrete.lean) proves the
  [five byte-level statements](MLKEM/Equivalence/Libcrux/FIPS203.lean)
  for the extracted portable Rust functions. Inputs need no key-validity
  hypothesis. The extra ciphertext argument to the Rust private-key check
  is arbitrary.
* [Gaudi](MLKEM/Equivalence/Gaudi/GaudiToPure.lean) and
  [Rust](MLKEM/Equivalence/Libcrux/RustToPure.lean) refine the same structured
  operations. The [composition](MLKEM/Equivalence/Composition.lean) and the
  [security results](VERIFICATION.md#results) retain their existing scope.

The deterministic interface takes explicit seeds. `none` represents
nontermination of rejection sampling. Implicit rejection returns a shared
key. The validators are separate operations. Randomness generation, checks
on untyped lengths, erasure and side channels are outside this result.
A second implementation would need its own refinement proof.

## Reproduce the checks

With the [project dependencies](VERIFICATION.md) available, run

```sh
lake build FIPS203
lake env lean tests/FIPS203Audit.lean
lake build MLKEM.Equivalence.Audit
```

The [standalone audit](tests/FIPS203Audit.lean) checks the compiled import
graph, the public definitions and round-trip proofs for unexpected axioms,
and the parameters and lengths against Tables 2 and 3. The pure interface
uses only Lean's `propext`, `Classical.choice` and `Quot.sound`. The concrete
Rust theorem also depends on the existing Aeneas formatter type
`Aeneas.Std.core.fmt.Formatter`. The [equivalence audit](MLKEM/Equivalence/Audit.lean)
checks that list during the build.

### NIST ACVP cases

The [pinned libcrux checkout](VERIFICATION.md#reproduce-the-rust-extraction)
includes [four JSON files](https://github.com/celabshq/libcrux/tree/5669b5db513996f66559c02ce943b7c7873f1fb2/crates/testing/kats/acvp/mlkem-1_1_0_43)
from [NIST ACVP-Server v1.1.0.43](https://github.com/usnistgov/ACVP-Server/commit/975de31eb83d87039ec88934fdc47d8c312b892d).
The [runner](tests/FIPS203Vectors.lean) executes the Lean specification
with the concrete FIPS 202 instance. Expected results come from the ACVP
files. The Rust functions and EasyCrypt play no part in this comparison.

CI compiles the runner with Lake. To reproduce this locally, run both
commands after any changes to the Lean sources.

```sh
lake build fips203-vectors
python3 tests/fips203_vectors.py libcrux/crates/testing/kats/acvp/mlkem-1_1_0_43 --jobs 2 --native
```

To use the Lean interpreter, run `lake build FIPS203 MLKEM.Models.Gaudi.Keccak`
and omit `--native` from the Python command.

The full run covers 270 cases. Each parameter set has 25 key generations,
25 encapsulations, 10 decapsulations from seed pairs, 10 from stored keys
and 10 cases for each key check. The key generation data is labelled
`FIPS203` and the remaining groups `FIPS203-tr1`. Pull requests, pushes to
`main` and manual CI runs all use the full suite.

For a quick local check, add `--smoke` to the Python command above.
This runs the same 30 cases as the Nix check, ten per parameter set.
Each set includes one key generation, one encapsulation, successful and
implicitly rejected decapsulation with each key format, and valid and invalid
examples for both key checks. The selector identifies implicit rejection by
comparing the expected key with `J(z || c)`. Lean checks the original ACVP
answer in every case. These regression tests do not confer NIST validation.
