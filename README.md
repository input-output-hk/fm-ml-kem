# ML-KEM in Lean

Run `lake exe cache get` and `lake build` from the repository root with
Elan installed. The build downloads the pinned Lean dependencies. The Rust
translation is checked in, so building it requires only the Lean toolchain.
Import `MLKEM` to access the pure specification, both models and the proofs.

[CI](.github/workflows/lean.yml) runs the build, axiom audits and a
[Gaudi regression test](tests/Lossless.lean), compares Keccak with
Python’s `hashlib`, and replays the project with Lean’s kernel.
To run the same checks locally after fetching the cache, use

```sh
lake build
lake env lean tests/Lossless.lean
python3 tests/keccak.py
LEAN_NUM_THREADS=2 lake env leanchecker -v MLKEM
```

**Lean proves all 15 equivalences** in [Complete.lean](MLKEM/Equivalence/Complete.lean).
The theorem `MLKEM.Equivalence.allVariants` covers key generation, encapsulation,
decapsulation and both validators for ML-KEM-512, 768 and 1024. It connects
the portable Rust extraction to the Gaudi port of Formosa through a shared
pure specification. [`MLKEM.Equivalence.concreteAgreement`](MLKEM/Equivalence/Concrete.lean)
supplies the [hash proof](MLKEM/Equivalence/Libcrux/Keccak/KeccakSponge.lean) for the executable
FIPS 202 instance. See the [translation assumptions](#translation-choices-and-assumptions)
for the scope of the Rust model. The [equivalence guide](MLKEM/Equivalence/README.md)
groups the supporting lemmas by topic.

**Lean proves IND-CCA bounds for ML-KEM-768 and ML-KEM-1024 in the
random oracle model.** For the portable Rust implementation, open the expanded
[768 theorem](MLKEM/Security/Libcrux/RustSecurity.lean#L56-L116) or
[1024 theorem](MLKEM/Security/Libcrux/RustSecurity.lean#L138-L198). The
[implementation guide](MLKEM/Security/Libcrux/README.md#review-the-implementation-bound)
links each game to its adversary, oracle and extracted functions.
The default build audits the [source proofs](MLKEM/Security/Specification/MLKEMSecurity.lean)
and the [portable libcrux corollaries](MLKEM/Security/Libcrux/Concrete.lean).
The [bound](MLKEM/Security/Libcrux/README.md#source-contract) depends on hashed
MLWE, primitive advantages, decryption failure and adversary conditions.
The [specification bounds](MLKEM/Security/Specification/Concrete.lean) discharge matrix
termination using the [Lean Keccak implementation](MLKEM/Models/Gaudi/Keccak.lean).
The Rust corollaries also discharge hash agreement. The
[correctness theorems](MLKEM/Security/Libcrux/Correctness.lean) bound failure by `f + hs + 2 * prf`
under the base failure and generator assumptions. Both games use a shared
random oracle for the message and public-key hash. Replacing it with deterministic
SHA3-512 needs a separate argument. Formosa's noise hypothesis excludes
ML-KEM-512. See the [security proof guide](MLKEM/Security/Specification/README.md#proof-directories)
and the [Rust transfer guide](MLKEM/Security/Libcrux/README.md#proof-directories) to
trace the reductions through the repository.

## Repository map

| Layer | Where to start |
| --- | --- |
| [Models](MLKEM/Models/) | Compare the [Gaudi procedures](MLKEM/Models/Gaudi/MLKEM.lean), [functional specification](MLKEM/Models/Functional/MLKEM.lean) and [portable libcrux extraction](MLKEM/Models/Libcrux/Portable.lean). |
| [Equivalence](MLKEM/Equivalence/) | Read the [agreement statements](MLKEM/Equivalence/Statements.lean) and [proof for all three variants](MLKEM/Equivalence/Complete.lean). |
| [Specification security](MLKEM/Security/Specification/) | Inspect the [ML-KEM-768](MLKEM/Security/Specification/Security768.lean) and [ML-KEM-1024](MLKEM/Security/Specification/Security1024.lean) bounds alongside Formosa. |
| [Libcrux security](MLKEM/Security/Libcrux/) | Start with the [expanded IND-CCA bounds](MLKEM/Security/Libcrux/RustSecurity.lean) for the extracted implementation. |

## Definitions

The Gaudi port follows [Formosa's algorithmic specification](https://github.com/formosa-crypto/formosa-libjade/tree/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem/spec).
Use `MLKEM.Models.Gaudi` with a local `Params` instance (`params512`, `params768`
or `params1024`) and a `Keccak` instance. To use the executable model,
declare `attribute [local instance] MLKEM.Models.Gaudi.FIPS202.keccak`.
The module aliases `MLKEM512`,
`MLKEM768` and `MLKEM1024` specialize the generic module.
The Aeneas translation of [libcrux](https://github.com/celabshq/libcrux/tree/5669b5db513996f66559c02ce943b7c7873f1fb2/libcrux-ml-kem)
uses `MLKEM.Models.Libcrux.mlkem512.portable`, `mlkem768.portable` and `mlkem1024.portable`.

| libcrux | Gaudi | Interface to relate |
| --- | --- | --- |
| `generate_key_pair` | `MLKEM.keygen_internal` | Split 64 bytes into two seeds. Pair the correct public and secret fields. |
| `encapsulate` | `MLKEM.encaps_internal` | Same public key and 32 random bytes. Concatenate ciphertext components in order. |
| `decapsulate` | `MLKEM.decaps_internal` | Gaudi takes ciphertext first. Compare the returned secret including implicit rejection. |
| `validate_public_key` | `checkEk` | Re-encode the decoded coefficients. |
| `validate_private_key` | `checkDk` | Rust also takes a typed ciphertext for the length check. |

### Randomness at the extraction boundary

[The extraction script](extraction/run.sh#L32-L46) selects the portable
Rust operations for all three variants. Those operations already accept
random bytes from the caller. Charon and Aeneas preserve the arguments
in [the generated Lean functions](MLKEM/Models/Libcrux/Portable.lean#L9494-L9536).
Key generation uses the first 32 bytes as the seed `d` and the last 32
as the implicit rejection secret `z`. Encapsulation takes the 32-byte
message `m`. Decapsulation uses the stored `z` if re-encryption fails.

The equivalences hold for every choice of identical input bytes.
The [RNG wrappers](https://github.com/celabshq/libcrux/blob/5669b5db513996f66559c02ce943b7c7873f1fb2/libcrux-ml-kem/src/mlkem768.rs#L574-L601)
call `try_fill_bytes` outside these functions. The extraction does not
verify the caller's entropy source or the wrapper's error handling.
The security games specify their sampling distributions separately.

### Checked wrappers

[Checked.lean](MLKEM/Equivalence/Checked.lean) also proves how to use the Rust
functions together to match Gaudi's checked wrappers `MLKEM.encaps_derand`
and `MLKEM.decaps`. The caller runs the key validator first. A failed
check returns a false flag and zero outputs. On success the caller runs
the raw operation and returns a true flag. For decapsulation the flag
reports key validation, so it remains true on implicit ciphertext rejection.
These two call sequences are defined in Lean and use the extracted functions.

## Pure specification and proof status

[MLKEM.Models.Functional.MLKEM](MLKEM/Models/Functional/MLKEM.lean) imports just the mathematical
definitions and [functional sampler](MLKEM/Models/Functional/Sampling.lean). It uses the
same field arithmetic, encoding, noise functions, validators and hash
parameters as the Gaudi port. The sampler filters 12-bit candidates in stream
order and collects the first 256 coefficients using a least fixed point.

The three pure KEM functions return `Option`. A `some` result includes the
fallback secret for a rejected ciphertext. A `none` result means the
sampler diverges. There is no cutoff on the number of SHAKE blocks.

[GaudiKEM.lean](MLKEM/Equivalence/Gaudi/GaudiKEM.lean) proves all three
[Gaudi-to-pure statements](MLKEM/Equivalence/Gaudi/GaudiToPure.lean) for arbitrary
parameters and hash functions. On success the Gaudi procedure returns the
pure result with probability one and preserves global memory. If the sampler
diverges, its denotation has zero mass.

* [GaudiBlock.lean](MLKEM/Equivalence/Gaudi/GaudiBlock.lean) proves that each SHAKE block
  contributes exactly the accepted prefix that fits in the polynomial.
  [GaudiSample.lean](MLKEM/Equivalence/Gaudi/GaudiSample.lean) relates the two least
  fixed points, including streams that never supply enough coefficients.
* [GaudiMatrix.lean](MLKEM/Equivalence/Gaudi/GaudiMatrix.lean) proves the nested matrix
  loops for both index orders. [GaudiPKE.lean](MLKEM/Equivalence/Gaudi/GaudiPKE.lean)
  lifts this to K-PKE key generation, encryption and decryption.

### Rust refinement

[Complete.lean](MLKEM/Equivalence/Complete.lean) proves the three
[Rust-to-pure statements](MLKEM/Equivalence/Libcrux/RustToPure.lean) in `rustToPure`.
[Composition.lean](MLKEM/Equivalence/Composition.lean) combines the two refinements
with the validator proofs. No separate arithmetic, sampler or byte layout
hypotheses are needed.

[Compute.lean](MLKEM/Equivalence/Libcrux/KeyGen/Compute.lean) proves `Product.rustKeygen` against
the pure specification and `Product.keygen` against the Gaudi procedure.
For every pair of input seeds the packed keys agree byte for byte on
termination, and divergence agrees as well. `Transform.forward` gives the
pure NTT modulo 3329 with signed coefficients in [−1664, 1664].

* [Matrix expansion](MLKEM/Equivalence/Libcrux/Matrix/Matrix.lean) agrees coefficient by
  coefficient for every seed, rank and transpose setting under
  `Shake128Agreement`. Rust writes each sample to a destination selected by
  the flag. The pure model selects the order of the seed indices instead,
  so Rust `true` corresponds to pure `false`. The [sampling loop](MLKEM/Equivalence/Libcrux/Matrix/MatrixLoop.lean)
  covers streams finishing at different times and divergence of any stream.
* [Key generation](MLKEM/Equivalence/Libcrux/KeyGen/KeySteps.lean) covers the KEM wrapper,
  seed derivation, matrix expansion and the control flow around arithmetic.
  [NoisePRF.lean](MLKEM/Equivalence/Libcrux/Noise/NoisePRF.lean) verifies nonce increments and
  batched SHAKE256. [Binomial.lean](MLKEM/Equivalence/Libcrux/Noise/Binomial.lean) proves
  both centered binomial samplers for every input byte string of the
  required length. This includes the signed bounds and equality modulo 3329
  for each of the 256 coefficients. [KeySerialize.lean](MLKEM/Equivalence/Libcrux/KeyGen/KeySerialize.lean)
  verifies both K-PKE outputs for signed representatives.
* [TransformMath.lean](MLKEM/Equivalence/Libcrux/NTT/Forward/TransformMath.lean) proves that seven
  butterfly layers compute the pure closed-form NTT. [Twiddles.lean](MLKEM/Equivalence/Libcrux/NTT/Forward/Twiddles.lean)
  checks all 128 extracted Montgomery constants. `Transform.sampled` proves
  the complete portable forward NTT for every polynomial represented by
  coefficients in [−3, 3]. This includes the [first layer](MLKEM/Equivalence/Libcrux/NTT/Forward/FirstLayer.lean),
  [wide](MLKEM/Equivalence/Libcrux/NTT/Forward/WideLayers.lean) and [inner](MLKEM/Equivalence/Libcrux/NTT/Forward/InnerLayers.lean)
  loops, [Montgomery multiplication](MLKEM/Equivalence/Libcrux/NTT/Montgomery.lean) and final
  [Barrett reduction](MLKEM/Equivalence/Libcrux/NTT/Barrett.lean).
* [BaseProduct.lean](MLKEM/Equivalence/Libcrux/NTT/Products/BaseProduct.lean) and [ProductPoly.lean](MLKEM/Equivalence/Libcrux/NTT/Products/ProductPoly.lean)
  verify all 128 quadratic products, including the inverse Montgomery factor.
  [DotLoop.lean](MLKEM/Equivalence/Libcrux/NTT/Products/DotLoop.lean) relates Rust's running sum to the pure
  right fold. [Accumulate.lean](MLKEM/Equivalence/Libcrux/NTT/Products/Accumulate.lean) verifies conversion
  to standard residues, addition of error and reduction. `Product.compute`
  combines these proofs for the full matrix product plus error.
* [VectorU.lean](MLKEM/Equivalence/Libcrux/NTT/Forward/VectorU.lean) proves the forward NTT for
  decompressed ciphertext coefficients. [InverseMath.lean](MLKEM/Equivalence/Libcrux/NTT/Inverse/InverseMath.lean)
  derives the inverse layers from the direct field sum. [Inverse.lean](MLKEM/Equivalence/Libcrux/NTT/Inverse/Inverse.lean)
  proves the portable inverse and the deferred scaling by 1441. The input bound
  of 8800 covers four products of two 12-bit polynomials, each bounded by 2200.
* [CipherMatrix.lean](MLKEM/Equivalence/Libcrux/PKE/CipherMatrix.lean) and [CipherDot.lean](MLKEM/Equivalence/Libcrux/PKE/CipherDot.lean)
  prove the arithmetic for both ciphertext components and the recovered
  polynomial, given decoded inputs and sampled noise with the stated bounds.
  They include the addition of error and message, or subtraction on decryption,
  [after inversion](MLKEM/Equivalence/Libcrux/NTT/Inverse/InverseOutput.lean).
* [CipherNoise.lean](MLKEM/Equivalence/Libcrux/PKE/CipherNoise.lean) proves encryption's error
  vector and last error polynomial, including the final nonce at twice the rank.
  [CipherCodecs.lean](MLKEM/Equivalence/Libcrux/PKE/CipherCodecs.lean) combines the arithmetic,
  noise proofs and ciphertext slice operations using the codecs below.
* [Message.lean](MLKEM/Equivalence/Libcrux/Codecs/Message/Message.lean) and [MessageRead.lean](MLKEM/Equivalence/Libcrux/Codecs/Message/MessageRead.lean)
  verify both one-bit message codecs. [Reciprocal.lean](MLKEM/Equivalence/Libcrux/Codecs/Reciprocal.lean)
  proves the reciprocal multiplication and shift compute exact rounding for
  every field value at widths up to 11 bits. [Quantize.lean](MLKEM/Equivalence/Libcrux/Codecs/Quantize.lean)
  and [Decompress.lean](MLKEM/Equivalence/Libcrux/Codecs/Decompress.lean) cover the corresponding
  16-lane arithmetic.
* [BitLayout.lean](MLKEM/Equivalence/Libcrux/Codecs/Ciphertext/BitLayout.lean) and [BitWindow.lean](MLKEM/Equivalence/Libcrux/Codecs/Ciphertext/BitWindow.lean)
  relate the extracted shifts and masks to the pure bit sums. The vector
  and final polynomial use 10 and 4 bits per coefficient for ML-KEM-512
  and 768, and 11 and 5 bits for ML-KEM-1024.
  [WriteCipher.lean](MLKEM/Equivalence/Libcrux/Codecs/Ciphertext/WriteCipher.lean) proves that writing one
  polynomial at a time gives the same bytes as the pure vector encoding.
  [ReadCipher.lean](MLKEM/Equivalence/Libcrux/Codecs/Ciphertext/ReadCipher.lean) proves that decoding full
  chunks of the ciphertext leaves the shorter final polynomial for the
  second decoder. The proofs cover arbitrary correctly sized ciphertexts.
* [Encapsulation](MLKEM/Equivalence/Libcrux/KEM/Encapsulation.lean) covers hashing the
  original key bytes and splitting the digest. [EncryptionKey.lean](MLKEM/Equivalence/Libcrux/PKE/EncryptionKey.lean)
  proves public-key decoding modulo 3329 and expansion of the transposed
  matrix. Key generation and encapsulation both have separate proofs that
  matrix divergence propagates to the public APIs.
* [Decapsulation](MLKEM/Equivalence/Libcrux/KEM/Decapsulation.lean) reuses the encryption
  proof. [Rejection.lean](MLKEM/Equivalence/Libcrux/KEM/Rejection.lean) verifies the four
  secret-key fields and the rejection hash on the received ciphertext.
  [SelectSecret.lean](MLKEM/Equivalence/Libcrux/KEM/SelectSecret.lean) verifies the comparison
  and masked choice. [Decryption.lean](MLKEM/Equivalence/Libcrux/PKE/Decryption.lean) keeps
  the full range 0 through 4095 of Rust's decoded secret coefficients and
  proves their agreement modulo 3329.

### Validators

Both validators are proved for all three parameter sets and every correctly
sized key, including malformed keys.

* [PublicKey.lean](MLKEM/Equivalence/Libcrux/KEM/PublicKey.lean) proves public-key validation
  without hash assumptions. [Packing.lean](MLKEM/Equivalence/Libcrux/Codecs/Keys/Packing.lean) relates
  the pure bit sums to three bytes per coefficient pair.
  [Decode.lean](MLKEM/Equivalence/Libcrux/Codecs/Keys/Decode.lean) proves the portable decoder reduces
  each coefficient modulo 3329. [Encode.lean](MLKEM/Equivalence/Libcrux/Codecs/Keys/Encode.lean)
  proves byte-for-byte agreement after re-encoding and copying the seed.
* [PrivateKey.lean](MLKEM/Equivalence/Libcrux/KEM/PrivateKey.lean) proves private-key validation
  under the SHA3-256 agreement hypothesis.

[Sampling.lean](MLKEM/Equivalence/Libcrux/Matrix/Sampling.lean) proves that the pure sampler may
consume three initial blocks together. The first two blocks yield at most
224 accepted coefficients.

## Equivalence statements

[MLKEM.Equivalence.Statements.AllVariants](MLKEM/Equivalence/Statements.lean) combines
all five operations for each parameter set. To inspect the proof, run
the following in Lean.

```lean
import MLKEM
open MLKEM.Models.Gaudi MLKEM.Equivalence MLKEM.Equivalence.Statements
open MLKEM.Equivalence.Libcrux

example : AllVariants := allVariants
#print axioms allVariants
#print axioms SHA3.hashAgreement
#check @concreteAgreement params512
#check @concreteAgreement params768
#check @concreteAgreement params1024
#print Agrees
#print Encapsulate
#check @Product.keygen params768
#check @encapsulate params768
#check @decapsulate params768
#check validatePublicKey
#check validatePrivateKey
#check gaudiToPure
#check rustToPure
#check checkedEncapsulate
#check checkedDecapsulate
#check noFailure
```

[Wire.lean](MLKEM/Equivalence/Statements/Wire.lean) binds the fifteen Rust functions and
packs Gaudi inputs and outputs into their fixed-size Rust types. The targets
cover every correctly sized byte string, including noncanonical keys. The raw
KEM functions correspond to the internal procedures. The two validators have
separate Boolean equality targets.

[Coverage.lean](MLKEM/Equivalence/Coverage.lean) proves that packing is bijective
for seeds, key-generation coins, both key types, ciphertexts and key pairs.
Every fixed-size Rust input has a unique model representation. As a
corollary, `noFailure` rules out an Aeneas `.fail` result for all five
functions on arbitrary extracted inputs under the hash agreement hypotheses.

On Rust success, Gaudi must return one matching result with probability one
and preserve global state for every initial memory. Rust failure violates the
target. Rust divergence requires zero Gaudi termination mass. For the executable Keccak instance,
[`Specification.Concrete.matrixTotal`](MLKEM/Security/Specification/Concrete.lean) proves that the
unbounded matrix sampler terminates for all three variants.

[Hashes.lean](MLKEM/Equivalence/Statements/Hashes.lean) states the hash hypotheses.
The public-key check is unconditional. The private-key check needs SHA3-256.
The three KEM operations assume full hash agreement, including the first
three SHAKE128 blocks and every subsequent block. [KeccakSponge.lean](MLKEM/Equivalence/Libcrux/Keccak/KeccakSponge.lean)
proves these premises for the executable instance. The proof covers

* [All 24 Keccak-f rounds](MLKEM/Equivalence/Libcrux/Keccak/Keccak.lean), including the in-place updates
* [Little-endian word loads](MLKEM/Equivalence/Libcrux/Keccak/KeccakLoad.lean) and [padding](MLKEM/Equivalence/Libcrux/Keccak/KeccakPadding.lean)
* [Full and partial writes](MLKEM/Equivalence/Libcrux/Keccak/KeccakStore.lean) and the [output loop](MLKEM/Equivalence/Libcrux/Keccak/KeccakOutput.lean)
* [Incremental SHAKE128](MLKEM/Equivalence/Libcrux/Keccak/KeccakShake.lean) for 34-byte matrix inputs

These functional statements do not address timing or side channels.

## Translation choices and assumptions

* `MLKEM/Models/Gaudi/Algebra.lean` implements Parameters, GFq, Rq and VecMat using fixed
  vectors, ZMod 3329, exact integer rounding and the closed-form NTT.
  `Serialization.lean` packs least-significant bits first and combines the EC
  encode/decode and compression calls where they occur together.
* `Sampling.lean` threads a local SHAKE128 state through an unbounded Gaudi
  loop. Each matrix entry starts with a fresh absorb. The CBD bit loop and
  fixed-size noise vectors use functional definitions. `KPKE.lean` factors out
  the two matrix loops. `MLKEM.lean` defines the five KEM procedures.
* The Gaudi FIPS 202 primitives are parameters. [SHA-3](MLKEM/Models/Libcrux/Sha3.lean)
  comes from a second Aeneas extraction of the pinned portable backend.
  [The script](extraction/sha3.sh) uses optimized release MIR. Aeneas reports
  two translation errors for closures of disabled debug assertions.
  [The adapter](extraction/adapt_sha3.py) drops only those unused groups,
  checks the remaining code, repairs rate binders and models zeroization.
  The build audits the seven entry points and the proof of [HashAgreement](MLKEM/Equivalence/Statements/Hashes.lean).
* `extraction/adapt.py` corrects Lean name shadowing, an implicit length binder,
  and the identity backward maps for mutable references passed through
  `black_box` and `classify_mut_slice`. The functional models treat the former
  as identity and zeroization as clearing values. `MLKEM/Models/Libcrux/Externals.lean`
  supplies array traversal and equality models. These adaptations are trusted
  and can be reviewed against `.work/Portable.lean` after extraction.
* [Audit.lean](MLKEM/Equivalence/Audit.lean) checks the transitive axiom dependencies
  of `allVariants`, the checked wrappers, `noFailure` and the key pair
  bijection during `lake build`. It allows only the standard Lean axioms
  and Aeneas's opaque formatter type.
  Unused iterator and range-step axioms in the generated files and `sorryAx`
  are absent from these dependencies.

## Reproduce the Rust extraction

The scripts expect a full libcrux checkout in `libcrux/`, Rustup with Cargo
on PATH, Python 3 and a built Aeneas checkout at `../aeneas` (override with
`AENEAS_DIR`). Use the [pinned Aeneas build prerequisites](https://github.com/AeneasVerif/aeneas/blob/74a460a2f80ecea481bbdf1a08f881633c3bb097/README.md#installation--build).
For fresh checkouts run the following from the project root.

```sh
git clone https://github.com/celabshq/libcrux.git libcrux
git -C libcrux checkout --detach 5669b5db513996f66559c02ce943b7c7873f1fb2
git clone https://github.com/AeneasVerif/aeneas.git ../aeneas
git -C ../aeneas checkout --detach 74a460a2f80ecea481bbdf1a08f881633c3bb097
make -C ../aeneas setup-charon
make -C ../aeneas build-bin
bash extraction/run.sh
lake build
git diff --exit-code -- MLKEM/Models/Libcrux/Portable.lean MLKEM/Models/Libcrux/Sha3.lean
```

The extraction uses Charon `a1d98905` and Rust nightly 2026-08-18. It checks
the three Git revisions and the Cargo lockfile, extracts only the portable
packed operations and their dependencies, then applies the checked adaptations.
The original Rust files and tool sources require no patches.

## License

This project is licensed under [Apache-2.0](LICENSE).
The libcrux sources use [Apache-2.0](extraction/LICENSE-libcrux) and the Formosa sources use [CC0-1.0 or Apache-2.0](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/LICENSE).
