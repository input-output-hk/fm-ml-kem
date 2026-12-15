# ML-KEM models

| Model | Entry point | How to read the result |
| --- | --- | --- |
| Gaudi | [MLKEM.lean](Gaudi/MLKEM.lean) | The procedures follow Formosa's algorithmic specification. Their semantics give a distribution over return values and memory. |
| Functional | [MLKEM.lean](Functional/MLKEM.lean) | The three KEM operations return `Option`. A rejected ciphertext returns the fallback secret. Divergence in [matrix sampling](Functional/Sampling.lean) gives `none`. |
| Libcrux | [Portable.lean](Libcrux/Portable.lean) | The Aeneas translation of portable Rust uses `Result` to distinguish success, failure and divergence. The [wire interface](../Equivalence/Statements/Wire.lean) selects the fifteen entry points. |

The two executable hash implementations are the [Lean FIPS 202 model](Gaudi/Keccak.lean)
and the [portable Rust extraction](Libcrux/Sha3.lean).
[Externals.lean](Libcrux/Externals.lean) contains the handwritten models for
operations such as array traversal. See the [extraction notes](../../README.md#translation-choices-and-assumptions)
for the scope of the adaptations.

The [equivalence proofs](../Equivalence/) relate Gaudi and libcrux through
the same functional model.
