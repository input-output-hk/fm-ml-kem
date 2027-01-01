# ML-KEM verification guide

## Check the formalization

Follow the [README instructions](README.md#reproduce-the-proofs) for a complete
check on x86-64 Linux. Use `nix flake check -L` to see the build logs. Nix can
reuse successful checks when their inputs are unchanged.

The flake runs two checks.

- `extraction` compares the regenerated ML-KEM and SHA-3 models with the
  checked-in Lean sources.
- `formalization` builds the project with the regenerated models, including all
  three [axiom audits](MLKEM.lean). It checks the [FIPS 203 interface](FIPS203.md),
  runs the [30 ACVP smoke cases](FIPS203.md#nist-acvp-cases) and the nested-oracle
  and Keccak tests, then replays the compiled project modules with Lean’s kernel.

The first run downloads Lean, Rust, Aeneas and Charon. Nix uses
[lake-manifest.json](lake-manifest.json) and [package hashes](nix/lake-hashes.json)
to supply Lake’s dependencies. It checks the hashes of the Mathlib cache
and the Aeneas extraction tools. The build compiles the Aeneas Lean backend
and this project’s proofs from source in a separate directory and leaves
the checkout’s `.lake` directory untouched.

## Check the formalization with Lake

To use the checked-in extraction without Nix, install Git and
[Elan](https://github.com/leanprover/elan), then run

```sh
git clone https://github.com/input-output-hk/fm-ml-kem.git
cd fm-ml-kem
lake exe cache get
lake build
```

Elan selects the Lean version in [lean-toolchain](lean-toolchain).
The cache command downloads precompiled Mathlib files. A successful build
ends with `Build completed successfully` and includes all three axiom audits.
To regenerate the Lean models separately, see the
[Rust extraction instructions](#reproduce-the-rust-extraction).

## Run the remaining CI checks

After `lake build`, run these commands from the repository root with Python 3 installed.

```sh
lake env lean tests/FIPS203Audit.lean
lake env lean tests/SecurityAdmissibility.lean
lake env lean tests/Lossless.lean
python3 tests/keccak.py
LEAN_NUM_THREADS=2 lake env leanchecker -v FIPS203 MLKEM
```

The [FIPS 203 audit](tests/FIPS203Audit.lean) checks the compiled imports, axioms,
parameter sets and byte lengths. See the [specification guide](FIPS203.md) for
the correspondence with the standard and the vector tests.

The [admissibility test](tests/SecurityAdmissibility.lean) checks six sets of
reserved variables and four properties of the adversary interface.
[CI](.github/workflows/lean.yml) runs it separately because `lake build` only
builds the library and its dependencies. The remaining commands check nested
oracle calls, compare 112 Keccak results with Python’s `hashlib`, and replay
the compiled modules with Lean’s kernel.

### Check the EasyCrypt proof index

The [proof index](MLKEM/Security/Specification/Mapping.md) check uses the
[fidelity analyzer from fm-sha3](https://github.com/dfirsov/fm-sha3/blob/e8f24ef9e5a7354bc1ad883f65a06f4f797fa42e/scripts/ec_fidelity.py).
Check out the pinned analyzer and run the local Lean link and proof-style checks.

```sh
git clone --sparse --filter=blob:none https://github.com/dfirsov/fm-sha3.git .work/fm-sha3
git -C .work/fm-sha3 sparse-checkout set scripts
git -C .work/fm-sha3 checkout --detach e8f24ef9e5a7354bc1ad883f65a06f4f797fa42e
python3 scripts/check_fidelity.py
```

To check the EasyCrypt source names and line numbers as CI does, also run

```sh
git clone --filter=blob:none --no-checkout https://github.com/formosa-crypto/formosa-libjade.git .work/formosa-libjade
git -C .work/formosa-libjade checkout --detach 519f154039dbc3af58d638c812843b274cce4552
python3 scripts/check_fidelity.py --formosa .work/formosa-libjade
```

The check covers 123 direct matches and 12 related links. It flags changes in
coverage, raw judgments, extra state hypotheses, explicit footprint reasoning,
low-level rule applications and denotational reasoning in mapped judgments.
The auxiliary count covers only files with direct matches. It can change when
files move. Review the report before changing the limits in
[check_fidelity.py](scripts/check_fidelity.py).

This is a source-style check. The [statement review](MLKEM/Security/Specification/README.md#statement-review-for-768-and-1024)
compares the assumptions and conclusions separately.

## Manual check of the EasyCrypt restrictions

When changing adversary or oracle restrictions, compare the Lean declarations
with libjade using the pinned checkout above. This step requires `easycrypt`
on `PATH`. The Lean CI job runs the proof index check without installing EasyCrypt.

```sh
python3 tests/security_restrictions.py .work/formosa-libjade
```

The script asks EasyCrypt to typecheck module applications using the original
and translated exclusion lists in both directions. It also checks the outer
declarations as source text. See the [security audit](SECURITY_FIDELITY.md#public-exclusions)
for the scope differences the test expects.

## Results

[`MLKEM.Equivalence.rustFIPS203`](MLKEM/Equivalence/Concrete.lean) connects
the extracted Rust functions directly to the [FIPS 203 byte interface](FIPS203/Bytes.lean).
Its [statement](MLKEM/Equivalence/Libcrux/FIPS203.lean) covers all fixed-length
inputs, with the validators stated separately.

**Lean proves all 15 equivalences** in [Complete.lean](MLKEM/Equivalence/Complete.lean).
The theorem `MLKEM.Equivalence.allVariants` covers key generation, encapsulation,
decapsulation and both validators for ML-KEM-512, 768 and 1024. It connects
the portable Rust extraction to the Gaudi port of Formosa through a shared
pure specification. [`MLKEM.Equivalence.concreteAgreement`](MLKEM/Equivalence/Concrete.lean)
supplies the [hash proof](MLKEM/Equivalence/Libcrux/Keccak/KeccakSponge.lean) for the executable
FIPS 202 instance. The [equivalence guide](MLKEM/Equivalence/README.md)
groups the supporting lemmas by topic.

**Lean proves IND-CCA bounds for ML-KEM-768 and ML-KEM-1024 in the
random oracle model.** For the portable Rust implementation, open the expanded
[768 theorem](MLKEM/Security/Libcrux/RustSecurity.lean#L56-L112) or
[1024 theorem](MLKEM/Security/Libcrux/RustSecurity.lean#L133-L189). The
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
| [Models](MLKEM/Models/) | Compare the [Gaudi procedures](MLKEM/Models/Gaudi/MLKEM.lean), [functional specification](FIPS203/MLKEM.lean) and [portable libcrux extraction](MLKEM/Models/Libcrux/Portable.lean). |
| [Equivalence](MLKEM/Equivalence/) | Read the [agreement statements](MLKEM/Equivalence/Statements.lean) and [proof for all three variants](MLKEM/Equivalence/Complete.lean). |
| [Specification security](MLKEM/Security/Specification/) | Inspect the [ML-KEM-768](MLKEM/Security/Specification/Security768.lean) and [ML-KEM-1024](MLKEM/Security/Specification/Security1024.lean) bounds alongside Formosa. |
| [Libcrux security](MLKEM/Security/Libcrux/) | Start with the [expanded IND-CCA bounds](MLKEM/Security/Libcrux/RustSecurity.lean) for the extracted implementation. |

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
#print axioms rustFIPS203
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

## Reproduce the Rust extraction

### With Nix on x86-64 Linux

To regenerate and compare the models separately, run these commands from the project root.

```sh
nix build .#extract
nix build --no-link .#checks.x86_64-linux.extraction
```

The build produces `result/MLKEM/Models/Libcrux/{Portable,Sha3}.lean`.
It uses a checksum-pinned Aeneas release containing Charon, a pinned Rust
nightly and the crates in [Cargo.lock](extraction/Cargo.lock). Cargo runs
offline. The check compares both outputs byte for byte with the tracked
files. Neither command changes the Lean sources. For the full proof check,
run `nix flake check`.

The translator comes from the [Aeneas nightly at `e70d34e`](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.12.25-e70d34e).
Lake pins its [immediate successor `5a1b6eb`](https://github.com/AeneasVerif/aeneas/commit/5a1b6eb7abc81e3ec82724c23a4b027d5b7c0a91)
for the Lean 4.37.1 backend. Both revisions pin the same Charon. The only
translator change between them adds `assertInstancesCommuteLiftImpl` to
the reserved names. Both adaptation scripts reject that identifier.

### With local Aeneas and Rustup

The scripts expect a full libcrux checkout in `libcrux/`, Rustup with Cargo
on PATH, Python 3 and a built Aeneas checkout at `../aeneas` (override with
`AENEAS_DIR`). Use the [pinned Aeneas build prerequisites](https://github.com/AeneasVerif/aeneas/blob/e70d34ee2348bcac07f69e6ae5b0c874781d2965/README.md#installation--build).
For fresh checkouts run the following from the project root.

```sh
git clone https://github.com/celabshq/libcrux.git libcrux
git -C libcrux checkout --detach 5669b5db513996f66559c02ce943b7c7873f1fb2
git clone https://github.com/AeneasVerif/aeneas.git ../aeneas
git -C ../aeneas checkout --detach e70d34ee2348bcac07f69e6ae5b0c874781d2965
make -C ../aeneas setup-charon
make -C ../aeneas build-bin
bash extraction/run.sh
lake build
git diff --exit-code -- MLKEM/Models/Libcrux/Portable.lean MLKEM/Models/Libcrux/Sha3.lean
```

The extraction uses Charon `bea3fcc2` and Rust nightly 2026-11-25. It checks
the three Git revisions and the Cargo lockfile, extracts only the portable
packed operations and their dependencies, then applies the checked adaptations.
The original Rust files and tool sources require no patches.

## License

This project is licensed under [Apache-2.0](LICENSE).
The libcrux sources use [Apache-2.0](extraction/LICENSE-libcrux) and the Formosa sources use [CC0-1.0 or Apache-2.0](https://github.com/formosa-crypto/formosa-libjade/blob/519f154039dbc3af58d638c812843b274cce4552/LICENSE).
