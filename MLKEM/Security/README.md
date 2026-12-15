# ML-KEM security

Start with the [expanded libcrux theorems](Libcrux/RustSecurity.lean) to see
the adversary, implementation, games, assumptions and probability bound together.

| Variant | Specification | Portable libcrux |
| --- | --- | --- |
| ML-KEM-768 | [Formosa bound](Specification/Security768.lean) | [Implementation bound](Libcrux/RustSecurity.lean#L56-L116) |
| ML-KEM-1024 | [Formosa bound](Specification/Security1024.lean) | [Implementation bound](Libcrux/RustSecurity.lean#L138-L198) |

Both stages use the same [challenge game](Specification/Experiments/Games.lean)
and a shared random oracle. The bounds depend on the displayed cryptographic
and adversary hypotheses. ML-KEM-512 has different noise parameters and is
covered by the [functional equivalence proof](../Equivalence/Complete.lean) only.

1. [Specification](Specification/) proves the bound for Formosa's algorithms in Lean.
   Run `lake build MLKEM.Security.Specification.Audit` to check this stage independently.
2. [Libcrux](Libcrux/) proves that the extracted operations preserve the
   [winning probability](Libcrux/RustSecurity.lean#L28-L35) and transfers the bound.
   Run `lake build MLKEM.Security.Libcrux.Audit` to check this stage.

Use `lake build` to check both stages and all equivalence proofs.
