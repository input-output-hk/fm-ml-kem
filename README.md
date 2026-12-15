# Security of libcrux-ml-kem

We used [Gaudi’s Crypt](https://github.com/dominique-unruh/gaudis-crypt) in Lean to prove
[IND-CCA security bounds](MLKEM/Security/Libcrux/RustSecurity.lean) for
[libcrux-ml-kem](https://github.com/celabshq/libcrux/tree/5669b5db513996f66559c02ce943b7c7873f1fb2/libcrux-ml-kem).
The proof covers the portable Rust implementations of **ML-KEM-768** and
**ML-KEM-1024** in the random oracle model.

## Method

1. We ported [libjade’s EasyCrypt security proof for ML-KEM](https://github.com/formosa-crypto/formosa-libjade/tree/519f154039dbc3af58d638c812843b274cce4552/proofs/mlkem) to Gaudi’s Crypt.
2. We used [Aeneas](https://github.com/AeneasVerif/aeneas) to extract the portable Rust code into Lean.
3. We [proved equivalence](MLKEM/Equivalence/Complete.lean) for ML-KEM-512, 768 and 1024 by showing that the [abstract model](MLKEM/Models/Gaudi/MLKEM.lean) and the [extracted code](MLKEM/Models/Libcrux/Portable.lean) implement the same [functional specification](MLKEM/Models/Functional/MLKEM.lean).
4. We [transferred](MLKEM/Security/Libcrux/Refinement/FromSpec.lean) the [security bounds to the implementation](MLKEM/Security/Libcrux/RustSecurity.lean) by proving that the adversary’s winning probability stays the same.

## Reproduce the proofs

On **x86-64 Linux**, install Git and Nix, enable `nix-command` and `flakes`, then run

```sh
git clone https://github.com/input-output-hk/fm-ml-kem.git
cd fm-ml-kem
nix flake check
```

Nix regenerates the Lean models from Rust and compares them byte for byte with
the checked-in files. It builds the proofs against the regenerated models,
audits their axioms, runs the regression tests and replays the project modules
through Lean’s kernel.

[Build with Lake](VERIFICATION.md#check-the-formalization-with-lake) · [Verification guide](VERIFICATION.md) · [Apache 2.0 license](LICENSE) · [Upstream licenses](VERIFICATION.md#license)
