#!/usr/bin/env python3
"""Check the proof index and run the pinned fm-sha3 fidelity analysis on ML-KEM."""

import argparse
from collections import Counter
from functools import cache
from pathlib import Path
import re
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SPEC = ROOT / "MLKEM/Security/Specification"
SHA3 = ROOT / ".work/fm-sha3/scripts"
REV = "519f154039dbc3af58d638c812843b274cce4552"
BASE = f"https://github.com/formosa-crypto/formosa-libjade/blob/{REV}/proofs/mlkem/"
THEORIES = {
    "security/FO_TT", "security/FO_UU", "security/FO_MLKEM", "security/MLWE_PKE_Hash",
    "spec/properties/MLKEMSecurity", "spec/properties/Security768", "spec/properties/Security1024",
}
# Review changes to coverage when updating Mapping.md or the pinned analyzer.
DIRECT, RELATED, JUDGMENTS, MAX_AUX = 123, 12, 91, 130
ROW = re.compile(
    r"\| \[`([\w']+)`\]\(([^)]+)\.ec#L(\d+)\) \| "
    r"\[([^\]]+)\]\(([^)]+\.lean)#L(\d+)\) \|"
)
LEAN = re.compile(
    r"^\s*(?:(?:private|protected|noncomputable|local|@\[[^]]+\])\s+)*"
    r"(theorem|lemma|def|abbrev|equiv|hoare)\s+([\w'.]+)"
)
EC = re.compile(r"^\s*(?:(?:local|private)\s+)?(?:lemma|equiv|hoare)\s+([\w']+)(?![\w']|\s*<-)")


@cache
def lines(path):
    return path.read_text(encoding="utf-8").splitlines()


def source_declarations(path):
    """Preserve original line numbers while skipping nested EasyCrypt comments."""
    depth = 0
    for i, line in enumerate(lines(path), 1):
        code = []
        for part in re.split(r"(\(\*|\*\))", line):
            if part == "(*":
                depth += 1
            elif part == "*)":
                depth -= 1
            elif depth == 0:
                code.append(part)
        if match := EC.match(" ".join(code)):
            yield i, match[1]


def index(formosa):
    rows, seen = [], set()
    for i, line in enumerate(lines(SPEC / "Mapping.md"), 1):
        if not line.startswith("|") or line in ("| EasyCrypt | Lean |", "| --- | --- |"):
            continue
        row = ROW.fullmatch(line)
        if not row:
            raise ValueError(f"Mapping.md:{i}: malformed proof row")
        name, url, ec_line, label, file, lean_line = row.groups()
        theory = url.removeprefix(BASE)
        key = (theory, int(ec_line), name)
        if not url.startswith(BASE) or theory not in THEORIES or key in seen:
            raise ValueError(f"Mapping.md:{i}: unexpected source or duplicate row for {name}")
        seen.add(key)
        path = (SPEC / file).resolve()
        target = path.relative_to(ROOT).as_posix()
        n = int(lean_line)
        text = lines(path)[n - 1] if 0 < n <= len(lines(path)) else ""
        decl = LEAN.match(text)
        alias = re.match(r"`([\w']+)`", label)
        expected = alias[1] if alias else name
        # The byte-loop rows point to the sampler call inside the vector procedure.
        if alias and name in ("cbd_spec_eq", "cbdspec_correct"):
            if expected != "samplePolyCBD" or "samplePolyCBD 2 $bs" not in text:
                raise ValueError(f"Mapping.md:{i}: missing samplePolyCBD call at {file}:{n}")
        elif not decl or decl[2].split(".")[-1] != expected:
            raise ValueError(f"Mapping.md:{i}: expected {expected} at {file}:{n}")
        if not alias:
            if label != path.name or decl[1] not in ("lemma", "theorem"):
                raise ValueError(f"Mapping.md:{i}: invalid direct proof link for {name}")
            rows.append(f"Lean: `{target}`\n| {ec_line} | lemma | {name} | | `{name}` | done |")
    if formosa:
        source = formosa / "proofs/mlkem"
        inventory = {(t, i, name) for t in THEORIES
                     for i, name in source_declarations(source / f"{t}.ec")}
        if inventory != seen:
            raise ValueError(f"EasyCrypt index mismatch. Missing {sorted(inventory - seen)}. "
                             f"Unexpected {sorted(seen - inventory)}")
    if len(rows) != DIRECT or len(seen) - len(rows) != RELATED:
        raise ValueError(f"Review coverage of {len(rows)} direct and {len(seen) - len(rows)} related links")
    return rows


def check(rows):
    if not (SHA3 / "ec_fidelity.py").is_file():
        raise ValueError("Missing .work/fm-sha3/scripts/ec_fidelity.py. See VERIFICATION.md for the pinned checkout.")
    sys.path.insert(0, str(SHA3))
    import ec_fidelity as sha3

    # Feed the analyzer its native index format without maintaining a second mapping.
    with tempfile.TemporaryDirectory() as tmp:
        mapping = Path(tmp) / "Mapping.md"
        mapping.write_text("\n".join(rows) + "\n", encoding="utf-8")
        sha3.ROOT, sha3.MAPPING = ROOT, mapping
        reports = sha3.analyse()

    totals = Counter()
    failures = []
    for report in reports:
        totals.update(report["counts"])
        for category in ("unmatched", "raw", "term", "den", "fp", "overhead"):
            for item in report["items"].get(category, []):
                failures.append(f"{category}: {item}")
    print(f"{totals['ec_lemmas']} direct proofs, {RELATED} related links, "
          f"{totals['clean']}/{totals['judgment']} clean judgments, {totals['aux']} auxiliary theorems")
    if totals["ec_lemmas"] != DIRECT or totals["judgment"] != JUDGMENTS:
        failures.append("The number of classified proofs or judgments changed")
    if totals["aux"] > MAX_AUX:
        failures.append(f"Auxiliary theorem count exceeds {MAX_AUX}. Review the new declarations.")
    if failures:
        raise ValueError("\n".join(failures))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--formosa", type=Path, help=f"also check every source row against formosa-libjade at {REV}")
    args = parser.parse_args()
    try:
        check(index(args.formosa))
    except (ValueError, OSError) as exc:
        sys.exit(str(exc))
