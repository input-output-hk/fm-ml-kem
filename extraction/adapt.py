"""Adapt Aeneas 74a460a2 output to Lean 4.31. Fail closed on changes in emitted code."""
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
    replace_once(name, "Zswap.Models.Libcrux." + name)

for extra in (" (constant : Std.I16)", ""):
    declaration = "(vector : vector.portable.vector_type.PortableVector)" + extra
    result = " :\n  Result vector.portable.vector_type.PortableVector"
    replace_once(declaration + result, declaration + result.replace("Result ", "Result Zswap.Models.Libcrux."))

replace_once("PRFxN := fun (LEN : Std.Usize)", "PRFxN := fun {LEN : Std.Usize}")

# These generic identities return their input reference unchanged. When instantiated
# at &mut T, the missing backward function simply returns the updated pointee.
replace_once("let (i, black_box_back) ← core.hint.black_box value\n  let value1 := black_box_back i",
             "let value1 ← core.hint.black_box value")
replace_once("let (s, classify_mut_slice_back) ←", "let s ←")
replace_once("ok (classify_mut_slice_back s1)", "ok s1")

# Supply functional interpretations of the external models used on the selected paths.
replace_once("import Aeneas\n", "import Zswap.Models.Libcrux.Sha3\n")
models = {
    "Array.Insts.CoreCmpPartialEqShared0Slice.eq":
        "fun xs ys => Externals.equal cmpPartialEqInst xs.val ys.val",
    "core.array.iter.IntoIter": "List T",
    "Array.Insts.CoreIterTraitsCollectIntoIteratorTIntoIter.into_iter":
        "fun xs => ok xs.val",
    "core.array.iter.IntoIter.Insts.CoreIterTraitsIteratorIterator.next":
        "fun xs => ok (xs.head?, xs.drop 1)",
    "core.array.from_fn": "Externals.fromFn N opsfunctionFnMutFTupleUsizeTInst",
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
    models["libcrux_sha3.portable." + item] = "Zswap.Models.Libcrux.SHA3.portable." + item
for name, body in models.items():
    pattern = r"^axiom " + re.escape(name) + r"(?=\s).*?(?=\n\n)"
    signatures = re.findall(pattern, source, flags=re.MULTILINE | re.DOTALL)
    if len(signatures) != 1:
        raise ValueError(f"Unexpected declaration for {name}")
    signature = signatures[0]
    replace_once(signature, signature.replace("axiom ", "def ", 1) + " :=\n  " + body)

Path(sys.argv[2]).write_text(source)
