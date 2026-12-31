import FIPS203
import Lean.Util.CollectAxioms

/-! Check the compiled import graph of the specification and the dependencies
of its public operations and encoding proofs, independently of the Rust model. -/

open FIPS203

run_cmd do
  let env ← Lean.getEnv
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.getRoot == `FIPS203 then
      for dep in data.imports do
        unless #[`Init, `Std, `Mathlib, `FIPS203].contains dep.module.getRoot do
          throwError "{mod} imports {dep.module} outside the specification and Mathlib"
  for decl in #[``keyGenInternal, ``encapsInternal, ``decapsInternal,
      ``checkEncapsulationKey, ``checkDecapsulationKey,
      ``decodeEk_encodeEk, ``encodeEk_decodeEk, ``decodeDk_encodeDk, ``encodeDk_decodeDk,
      ``decodeCt_encodeCt, ``encodeCt_decodeCt] do
    for ax in ← Lean.collectAxioms decl do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "Unexpected axiom {ax} in {decl}"

-- FIPS 203, Tables 2 and 3.
private def parameters (p : Params) :=
  letI := p
  (kvec, eta1, eta2, du, dv)

private def byteCount {n : Nat} (_ : Bytes n) := n

private def lengths (p : Params) :=
  letI := p
  (byteCount (default : EncapsulationKey), byteCount (default : DecapsulationKey),
   byteCount (default : EncodedCiphertext), byteCount (default : Seed))

#guard parameters params512 == (2, 3, 2, 10, 4)
#guard parameters params768 == (3, 2, 2, 10, 4)
#guard parameters params1024 == (4, 2, 2, 11, 5)
#guard lengths params512 == (800, 1632, 768, 32)
#guard lengths params768 == (1184, 2400, 1088, 32)
#guard lengths params1024 == (1568, 3168, 1568, 32)
