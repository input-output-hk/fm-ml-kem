# ML-KEM equivalence proofs

Start with [Complete.lean](Complete.lean). Its theorem `MLKEM.Equivalence.allVariants`
covers key generation, encapsulation, decapsulation and both validators for
ML-KEM-512, 768 and 1024. [Concrete.lean](Concrete.lean) supplies the hash
agreement proof for the executable FIPS 202 instance.

## How the proofs fit together

[Composition.lean](Composition.lean) relates Gaudi and the portable Rust
extraction through the same [pure specification](../../FIPS203/MLKEM.lean).
[GaudiKEM.lean](Gaudi/GaudiKEM.lean) proves the Gaudi side.
[RustToPure.lean](Libcrux/RustToPure.lean) states the Rust side,
[Arithmetic.lean](Libcrux/Arithmetic.lean) breaks it into smaller obligations,
and `rustToPure` in [Complete.lean](Complete.lean) assembles the proof.
[Libcrux/FIPS203.lean](Libcrux/FIPS203.lean) lifts it to the [byte interface](../../FIPS203/Bytes.lean).
The theorem `rustFIPS203` in [Concrete.lean](Concrete.lean) supplies the hash proof.

| Folder | What to look for |
| --- | --- |
| [Statements](Statements.lean) | Agreement on all five operations, [wire formats](Statements/Wire.lean) and [hash hypotheses](Statements/Hashes.lean) |
| [Gaudi](Gaudi/) | Procedure execution, sampling loops and refinement of K-PKE and ML-KEM |
| [Libcrux/KEM](Libcrux/KEM/) | Key validation, encapsulation, decapsulation and implicit rejection |
| [Libcrux/KeyGen](Libcrux/KeyGen/) | Seed expansion, key generation, matrix-vector multiplication and key serialization |
| [Libcrux/PKE](Libcrux/PKE/) | Encryption, decryption and the two ciphertext components |
| [Libcrux/Matrix](Libcrux/Matrix/) | SHAKE128 streams, rejection sampling and matrix expansion |
| [Libcrux/Noise](Libcrux/Noise/) | SHAKE256 batches and centered binomial sampling |
| [Libcrux/NTT](Libcrux/NTT/) | Barrett and Montgomery reduction, [forward transforms](Libcrux/NTT/Forward/), [inverse transforms](Libcrux/NTT/Inverse/) and [products](Libcrux/NTT/Products/) |
| [Libcrux/Codecs](Libcrux/Codecs/) | Compression, decompression and byte layouts for [keys](Libcrux/Codecs/Keys/), [messages](Libcrux/Codecs/Message/) and [ciphertexts](Libcrux/Codecs/Ciphertext/) |
| [Libcrux/Keccak](Libcrux/Keccak/) | Permutation, sponge and portable SHA-3 and SHAKE agreement |

[Checked.lean](Checked.lean) covers the checked API and [Coverage.lean](Coverage.lean)
proves that packing covers every correctly sized input exactly once.
Run `lake build MLKEM.Equivalence.Audit` from the repository root to build the
equivalence proofs and [check their axiom dependencies](Audit.lean).

The [security reductions](../Security/Specification/README.md) and their
[transfer to Rust](../Security/Libcrux/README.md) are separate from these equivalence proofs.
