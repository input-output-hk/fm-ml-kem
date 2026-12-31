"""Adapt Aeneas e70d34ee output to Lean 4.37.1. Fail closed on changes in emitted code."""
from pathlib import Path
import sys
import re

source = Path(sys.argv[1]).read_text()


def replace_once(before, after):
    global source
    if source.count(before) != 1:
        raise ValueError(f"Expected exactly one occurrence of {before!r}")
    source = source.replace(before, after)


# Local arguments shadow two module names.
for name in (
    "vector.portable.arithmetic.montgomery_multiply_by_constant vector i",
    "vector.portable.arithmetic.barrett_reduce vector",
    "vector.traits.MONTGOMERY_R_SQUARED_MOD_FIELD_MODULUS\n\n/--",
    "matrix.compute_vector_u vectortraitsOperationsInst matrix",
):
    replace_once(name, "MLKEM.Models.Libcrux." + name)

for extra in (" (constant : Std.I16)", ""):
    declaration = "(vector : vector.portable.vector_type.PortableVector)" + extra
    result = " :\n  Result vector.portable.vector_type.PortableVector"
    replace_once(declaration + result, declaration + result.replace("Result ", "Result MLKEM.Models.Libcrux."))

replace_once("PRFxN := fun (LEN : Std.Usize)", "PRFxN := fun {LEN : Std.Usize}")

# The seven array initializers have unit environments. Pass the typed
# environment so Lean can infer the const parameters erased by ().
source, count = re.subn(
    r"(FnMutTupleUsizePolynomialRingElement\.call_mut\n +[\w ]+) \(\) i\n  ok pre",
    r"\1 c i\n  ok pre", source)
if count != 7:
    raise ValueError(f"Expected seven stateless array initializers, got {count}")

# These generic identities return their input reference unchanged. When instantiated
# at &mut T, the missing backward function simply returns the updated pointee.
replace_once("let (i, black_box_back) ← core.hint.black_box value\n  let value1 := black_box_back i",
             "let value1 ← core.hint.black_box value")
replace_once("let (s, classify_mut_slice_back) ←", "let s ←")
replace_once("ok (classify_mut_slice_back s1)", "ok s1")

# No selected entry point uses the derived Clone implementation.
clone = "libcrux_sha3.portable.KeccakState.Insts.CoreCloneClone"
start = source.index("/-- [libcrux_sha3::portable::{impl core::clone::Clone")
end = source.index("/-- [libcrux_sha3::portable::sha256]:", start)
if re.findall(r"^(?:def|axiom) (\S+)", source[start:end], re.MULTILINE) != [
    clone + ".clone", clone
] or clone in source[:start] + source[end:]:
    raise ValueError("Unexpected KeccakState clone implementation or use")
source = source[:start] + source[end:]

# Supply functional interpretations of the external models used on the selected paths.
replace_once("import Aeneas\n", "import MLKEM.Models.Libcrux.Sha3\n")
models = {
    "Array.Insts.CoreCmpPartialEqShared0Slice.eq":
        "fun xs ys => Externals.equal cmpPartialEqInst xs.val ys.val",
    "core.array.iter.IntoIter": "List T",
    "Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter":
        "fun xs => ok xs.val",
    "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next":
        "fun xs => ok (xs.head?, xs.drop 1)",
    "core.array.Array.map": "Externals.arrayMap opsfunctionFnMutFTupleTUInst",
    "core.hint.black_box": "fun x => ok x",
    "U8.Insts.Libcrux_secretsZeroizationZeroize.zeroize": "fun _ => ok 0#u8",
    "I16.Insts.Libcrux_secretsZeroizationZeroize.zeroize": "fun _ => ok 0#i16",
    "Array.Insts.Libcrux_secretsZeroizationZeroize.zeroize": "Externals.clear ZeroizeInst.zeroize",
}
# Resolve the SHA-3 externals against the separately extracted portable crate.
for item in ("KeccakState", "incremental.shake128_init", "incremental.shake128_absorb_final",
             "incremental.shake128_squeeze_first_three_blocks",
             "incremental.shake128_squeeze_next_block", "sha256", "sha512", "shake256"):
    models["libcrux_sha3.portable." + item] = "MLKEM.Models.Libcrux.SHA3.portable." + item
for name, body in models.items():
    pattern = r"^axiom " + re.escape(name) + r"(?=\s).*?(?=\n\n)"
    signatures = re.findall(pattern, source, flags=re.MULTILINE | re.DOTALL)
    if len(signatures) != 1:
        raise ValueError(f"Unexpected declaration for {name}")
    signature = signatures[0]
    replace_once(signature, signature.replace("axiom ", "def ", 1) + " :=\n  " + body)

if re.search(r"\b(?:sorry|axiom|assertInstancesCommuteLiftImpl)\b", source):
    raise ValueError("Incomplete extraction or incompatible Lean identifier")
Path(sys.argv[2]).write_text("\n".join(line.rstrip() for line in source.split("\n")))
