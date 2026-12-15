"""Cross-check the Lean FIPS 202 instance with hashlib after lake build."""

import hashlib
from pathlib import Path
import subprocess


PRELUDE = """import MLKEM.Models.Gaudi.Keccak
open MLKEM.Models.Gaudi.FIPS202

def msg (n : Nat) := (List.range n).map Nat.toUInt8

def stream : Nat → MLKEM.Models.Gaudi.State → List UInt8
  | 0, _ => []
  | n+1, s =>
    let (t, b) := keccak.shake128Squeeze s
    b.toList ++ stream n t
"""


def main():
    checks = []
    # Test the 34-byte matrix seed and both sides of each rate boundary.
    for n in (0, 1, 34, 71, 72, 73, 135, 136, 137, 167, 168, 169, 336, 777):
        data = bytes(i % 256 for i in range(n))
        cases = [
            (f"(keccak.sha3_256 (msg {n})).toList", hashlib.sha3_256(data).digest()),
            (f"(keccak.sha3_512 (msg {n})).toList", hashlib.sha3_512(data).digest()),
            (f"stream 4 (keccak.shake128Absorb (msg {n}))", hashlib.shake_128(data).digest(672)),
        ]
        for size in (0, 135, 136, 137, 391):
            cases.append((f"(keccak.shake256 (msg {n}) {size}).toList",
                          hashlib.shake_256(data).digest(size)))
        for expr, expected in cases:
            checks.append(f"#guard ({expr}) == {list(expected)}")
    subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=PRELUDE + "\n".join(checks),
        cwd=Path(__file__).resolve().parents[1],
        text=True,
        check=True,
    )
    print(f"Passed {len(checks)} Keccak checks against hashlib.")


if __name__ == "__main__":
    main()
