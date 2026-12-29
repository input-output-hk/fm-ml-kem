"""Compare the Lean byte interface with libcrux's pinned ML-KEM ACVP samples."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import subprocess


RUNNER = Path(__file__).with_name("FIPS203Vectors.lean")
# The order here is the input and output order of the FIPS 203 operations.
FIELDS = {
    "keygen": ("d z", "ek dk"),
    "encaps": ("ek m", "k c"),
    "decap_gen": ("d z c", "k"),
    "decap": ("dk c", "k"),
    "ekCheck": ("ek", "testPassed"),
    "dkCheck": ("dk", "testPassed"),
}
FUNCTION = {
    "encapsulation": "encaps",
    "encapsulationKeyCheck": "ekCheck",
    "decapsulationKeyCheck": "dkCheck",
}


def pairs(left, right, field):
    """Pair by group or case ID and reject missing or duplicate IDs on either side."""
    a, b = ({item[field]: item for item in items} for items in (left, right))
    if len(a) != len(left) or len(b) != len(right) or a.keys() != b.keys():
        raise ValueError(f"Missing or duplicate {field}")
    for index in sorted(a):
        yield a[index], b[index]


def cases(root, smoke):
    coverage = Counter()
    for subdir, mode, revision in [("keygen", "keyGen", "FIPS203"),
                                   ("encap-decap", "encapDecap", "FIPS203-tr1")]:
        prompt, results = (json.loads((root / subdir / name).read_text(encoding="utf-8"))
                           for name in ("prompt.json", "expectedResults.json"))
        if any(prompt[k] != results[k] for k in ("algorithm", "mode", "revision", "vsId")):
            raise ValueError(f"Mismatched ACVP files for {mode}")
        if (prompt["algorithm"], prompt["mode"], prompt["revision"]) != ("ML-KEM", mode, revision):
            raise ValueError(f"Expected ML-KEM {mode} {revision} samples")
        seen = set()
        for group, answers in pairs(prompt["testGroups"], results["testGroups"], "tgId"):
            param = group["parameterSet"].removeprefix("ML-KEM-")
            if not group["tests"]:
                raise ValueError(f"Empty {mode} group {group['tgId']}")
            for i, (test, answer) in enumerate(pairs(group["tests"], answers["tests"], "tcId")):
                if test["tcId"] in seen:
                    raise ValueError(f"Duplicate {mode} tcId {test['tcId']}")
                seen.add(test["tcId"])
                if subdir == "keygen":
                    op = "keygen"
                elif group["function"] == "decapsulation":
                    op = "decap" if "dk" in test else "decap_gen"
                else:
                    op = FUNCTION[group["function"]]
                coverage[param, op] += 1
                inputs, outputs = FIELDS[op]
                fields = [test[k] for k in inputs.split()]
                for k in outputs.split():
                    value = answer[k]
                    fields.append(str(int(value)) if k == "testPassed" else value)
                if not smoke or i == 0:
                    yield " ".join([op, param, str(test["tcId"]), *fields]) + "\n"
    expected = {(p, op): 25 if op in ("keygen", "encaps") else 10
                for p in ("512", "768", "1024") for op in FIELDS}
    if coverage != expected:
        raise ValueError(f"Incomplete or unexpected ACVP coverage: {coverage}")


def run(batch):
    result = subprocess.run(["lake", "env", "lean", "--run", str(RUNNER)],
                            input="".join(batch), text=True, stdout=subprocess.PIPE, check=True)
    if result.stdout.strip() != str(len(batch)):
        raise ValueError(f"Expected {len(batch)} results, got {result.stdout!r}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("fixtures", type=Path, help="path to mlkem-1_1_0_43")
    parser.add_argument("--smoke", action="store_true", help="run the first test of each group")
    parser.add_argument("--jobs", type=int, default=1, help="number of parallel Lean processes")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    tests = list(cases(args.fixtures, args.smoke))
    jobs = min(args.jobs, len(tests))
    with ThreadPoolExecutor(jobs) as pool:
        list(pool.map(run, [tests[i::jobs] for i in range(jobs)]))
    print(f"Passed {len(tests)} FIPS 203 ACVP cases across ML-KEM-512, 768 and 1024.")


if __name__ == "__main__":
    main()
