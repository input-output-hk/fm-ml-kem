"""Adapt the pinned portable SHA-3 release extraction for Lean 4.31."""
from pathlib import Path
import re
import sys

source = Path(sys.argv[1]).read_text()


def replace_once(before, after):
    global source
    if source.count(before) != 1:
        raise ValueError(f"Expected one occurrence of {before!r}")
    source = source.replace(before, after)


# Rust emits closure items from two debug_assert! calls even in release.
# In optimized MIR neither absorb method calls its debug-only closure.
# Aeneas fails on these two FnMut bodies. Drop only these unreachable items.
for method in ("absorb_block", "absorb_final"):
    name = "[libcrux_sha3::generic_keccak::{libcrux_sha3::generic_keccak::KeccakState<T, N>}::" + method
    start = source.index("/-- " + name + "::closure]")
    end = source.index("/-- " + name + "]:", start)
    if source[start:end].count("sorry") != 1:
        raise ValueError(f"Unexpected debug closure for {method}")
    source = source[:start] + source[end:]
    if method + ".closure" in source:
        raise ValueError(f"Reference to debug closure in {method}")
if "sorry" in source:
    raise ValueError("Incomplete SHA-3 extraction")

# RATE is implicit in the generated trait and cannot be inferred from its arguments.
for method in ("load_block", "load_last"):
    replace_once(method + " := fun (RATE : Std.Usize)", method + " := fun {RATE : Std.Usize}")
    call = "traitsAbsorbKeccakStateNInst." + method + " "
    replace_once(call, call + "(RATE := RATE) ")

# Same functional interpretation of libcrux_secrets as in adapt.py.
replace_once("import Aeneas\n", "import Zswap.Models.Libcrux.Externals\n")
for ty, body in (("U8", "fun _ => ok 0#u8"), ("U64", "fun _ => ok 0#u64"),
                 ("Array", "Zswap.Models.Libcrux.Externals.clear ZeroizeInst.zeroize")):
    name = ty + ".Insts.Libcrux_secretsZeroizationZeroize.zeroize"
    pattern = r"^axiom " + re.escape(name) + r"(?=\s).*?(?=\n\n)"
    signature, = re.findall(pattern, source, flags=re.MULTILINE | re.DOTALL)
    replace_once(signature, signature.replace("axiom ", "def ", 1) + " :=\n  " + body)

source = "\n".join(line.rstrip() for line in source.split("\n"))
Path(sys.argv[2]).write_text(source)
