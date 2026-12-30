"""Compare the public FO exclusions with the pinned libjade theories in EasyCrypt."""

import argparse
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
SPEC = ROOT / "MLKEM/Security/Specification"
REV = "519f154039dbc3af58d638c812843b274cce4552"
ML = "MLWE_PKE_Hash.MLWE_PKE_Hash."
LOCAL = {"T.Hybrid0.Count.c", "T.Hybrid0.HybOrcl.l", "T.Hybrid0.HybOrcl.l0",
         "T.Orclb1.bad", "T.H_bad_.c"}


def check_sources(repo):
    def git(*args):
        return subprocess.check_output(["git", "-C", repo, *args], text=True).strip()

    paths = ["proofs/mlkem/security"] + [
        f"proofs/mlkem/spec/properties/{name}.ec"
        for name in ("MLKEMSecurity", "Security768", "Security1024")]
    for line in git("ls-tree", "-r", REV, "--", *paths).splitlines():
        _, _, blob, path = line.split()
        if git("hash-object", "--no-filters", path) != blob:
            raise ValueError(f"{path} differs from {REV}")


def names_in_lean_check(name):
    """The Lean test proves equality to each of these explicit variable sets."""
    text = Path(__file__).with_name("SecurityAdmissibility.lean").read_text()
    match = re.search(rf"example : {name} = \(by\s+ec_region ([^)]+)\) := by", text)
    if not match:
        raise ValueError(f"Cannot find the equality for {name}")
    return {n.strip() for n in match[1].split(",")}


def fo_name(name):
    # The adapter stores pkh(pk) in Lean and pk in EasyCrypt.
    for prefix, replacement in [
        ("B1x2.hash", "B1x2._pk"), ("CountH.", "CountH."), ("RO.", "KEMROM.RO."),
        ("KEMROM.", "KEMROM."), ("RO1.", "UU.KEMROMx2.RO1."),
        ("RO2.", "UU.KEMROMx2.RO2."), ("J.PRF.", "UU.PseudoRF.PRF."),
        ("J.RF.", "UU.RF.RF."), ("FunRO.", "UU.RO1E.FunRO."),
        ("T.RO.", "UU.TT.PKEROM.RO."), ("T.Base.", "UU.TT.PKE."),
        ("T.", "UU.TT."), ("", "UU.")]:
        if name.startswith(prefix):
            return "FO_MLKEM." + replacement + name[len(prefix):]


def compare(mlkem, tmp):
    def compile_ec(name, body, expected_error=None):
        path = tmp / (name + ".ec")
        path.write_text("require import AllCore.\nrequire FO_MLKEM.\n" + body)
        result = subprocess.run(
            ["easycrypt", "compile", "-max-provers", "1", "-no-eco",
             "-I", mlkem / "security", path.name], cwd=tmp, text=True,
            stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=90)
        if expected_error:
            if result.returncode == 0 or expected_error not in result.stdout:
                raise RuntimeError(f"Expected {expected_error}\n{result.stdout[-1500:]}")
        elif result.returncode:
            raise RuntimeError(result.stdout[-1500:])
        return result.stdout

    adapter = names_in_lean_check("adapterState")
    uu = names_in_lean_check("uuState")
    tt = names_in_lean_check("ttState")
    corr = names_in_lean_check("correctnessVars")
    tight = names_in_lean_check("tightVars")
    if tt != {"T." + n for n in tight} or not LOCAL <= tt:
        raise ValueError("Check the TT declaration and section-local variables")
    for file, adv, name in [
        ("FO_MLKEM/TransformSecurity", "A", "adapterState"),
        ("FO_UU/CCAConclusion", "A", "uuState"),
        ("FO_UU/CCA/CCARecovery", "B", "ttState"),
        ("FO_TT/Tight", "A", "tightVars"),
        ("FO_TT/Conclusion", "A", "conclusionVars"),
        ("FO_TT/Correctness/Correctness", "A", "correctnessVars"),
    ]:
        if f"Module.Declared {adv} {name}" not in (SPEC / (file + ".lean")).read_text():
            raise ValueError(f"Check the exclusions in {file}")
    public = {fo_name(n) for n in (adapter | uu | tt) - LOCAL}
    # Expand the two *source* modules here. Lean groups or localizes their slots.
    extra = {f"{m}.{v}" for m, fields in [
        ("MLWE_PKE_HASH_PRG", "sd s e r e1 e2"), ("CB", "s e _A r e1 e2 n1 n2 u cu m")]
        for v in fields.split()}
    cases = {
        "FO_MLKEM.conclusion_fo_mlkem": public,
        "FO_MLKEM.UU.conclusion": {fo_name(n) for n in (uu | tt) - LOCAL},
        "FO_MLKEM.UU.conclusion_cpa": {fo_name(n) for n in (uu | tt) - LOCAL},
        "FO_MLKEM.UU.TT.conclusion_cpa": {fo_name(n) for n in tt - LOCAL},
        "FO_MLKEM.UU.TT.correctness": {fo_name("T." + n) for n in corr},
        ML + "conclusion": {ML + n for n in public | extra},
    }
    imports = "require MLWE_PKE_Hash.\n"
    non_tight = "FO_MLKEM.UU.TT.conclusion"
    printed = compile_ec("Signatures", imports + "".join(
        f"print {t}.\n" for t in [*cases, non_tight]))
    signatures = re.findall(r" ([\w.]+_ADV)\{([^}]+)\}", printed)
    binders = dict(zip([*cases, non_tight], signatures, strict=True))
    pcva, shared = binders[non_tight]
    if (pcva, shared) != binders[non_tight + "_cpa"]:
        raise ValueError("Check the shared TT section declaration")
    checks = imports
    for i, (lemma, names) in enumerate(cases.items()):
        interface, source = binders[lemma]
        mapped = ", ".join("-" + n for n in sorted(names))
        # EasyCrypt checks the module argument at each application, even for True.
        checks += f"""
lemma slots{i} (A <: {interface} {{{mapped}}}) : true by trivial.
lemma forward{i} (A <: {interface} {{{source}}}) : true.
proof. have h := slots{i} A. trivial. qed.
lemma reverse{i} (A <: {interface} {{{mapped}}}) : true.
proof. have h := {lemma} A. trivial. qed.
"""
    # Extract the oracle types from the printed premises. Keep -A in
    # both directions as we expand the module that protects the counters.
    counters = {
        "FO_MLKEM.CountH": ("FO_MLKEM.conclusion_fo_mlkem", "c_h"),
        "FO_MLKEM.UU.CountHx2": ("FO_MLKEM.UU.conclusion_cpa", "c_ht c_hu"),
        "FO_MLKEM.UU.TT.CountO": (non_tight + "_cpa", "c_h c_cvo c_pco"),
        "FO_MLKEM.UU.TT.CO1": ("FO_MLKEM.UU.TT.correctness", "pk sk counter i queried bad"),
    }
    oracles = set(re.findall(r"(FO_MLKEM\.[\w.]+)\{-(FO_MLKEM\.[\w.]+), -A\}", printed))
    if len(oracles) != 7:
        raise ValueError(f"Check the counting oracle types {oracles}")
    for i, (oracle, module) in enumerate(sorted(oracles)):
        lemma, fields = counters[module]
        variables = ", ".join(f"-{module}.{x}" for x in fields.split())
        base = f"(A <: {binders[lemma][0]}) (O <: {oracle}"
        for j, (left, right) in enumerate([(f"-{module}", variables), (variables, f"-{module}")]):
            tag = f"cb{i}{j}"
            checks += f"""
lemma {tag} {base} {{-A, {left}}}) : true by trivial.
lemma check_{tag} {base} {{-A, {right}}}) : true.
proof. have h := {tag} A O. trivial. qed.
"""
    compile_ec("Applications", checks)
    for thm, names in cases.items():
        print(f"{thm} passed both directions with {len(names)} public names")
    print("Seven counting oracle binders passed both directions")

    adv, source = binders["FO_MLKEM.conclusion_fo_mlkem"]
    fo = set(re.findall(r"-([\w.]+)", source))
    model = fo | {"CB", "MLWE_PKE_HASH_PRG", "SPEC_MODEL.CCA", "SPEC_MODEL.RO.RO"}
    final = model | {"NPRF.PRF", "NRF.RF"}
    for file, expected in [("MLKEMSecurity", [model, final]), ("Security768", [final]),
                           ("Security1024", [final])]:
        ec = (mlkem / "spec/properties" / (file + ".ec")).read_text()
        lists = re.findall(r"declare module A <: SPEC_MODEL.CCA_ADV\s*\{([^}]+)\}", ec)
        if [set(re.findall(r"-([\w.]+)", s)) for s in lists] != expected:
            raise ValueError(f"Review the outer restrictions in {file}")
    print("Outer declarations matched in MLKEMSecurity, Security768 and Security1024")

    # The non-tight TT theorem needs fewer globals. Check the precise difference.
    loose = names_in_lean_check("conclusionVars")
    loose = {fo_name("T." + n) for n in loose} - {fo_name(n) for n in LOCAL}
    full = cases["FO_MLKEM.UU.TT.conclusion_cpa"]
    prefixes = tuple("FO_MLKEM.UU.TT.PKE." + m for m in ("OWL_CPA.", "OWvsIND.Bowl.", "BOWp."))
    omitted = {n for n in full if n.startswith(prefixes)}
    if len(omitted) != 10 or loose != full - omitted:
        raise ValueError("Check the non-tight TT exclusions")
    partial = ", ".join("-" + n for n in sorted(loose))
    compile_ec("NonTight", f"""lemma probe (A <: {pcva} {{{partial}}}) : true.
proof. have h := {non_tight} A. trivial. qed.
""", "the module A is not allowed")
    print("Non-tight Lean TT omits ten public exclusions required in EasyCrypt")
    for local in sorted(LOCAL):
        compile_ec("Hidden", f"lemma probe (A <: {adv} {{-{fo_name(local)}}}) : true by trivial.\n",
                   "unknown module-level variable")
    incomplete = ", ".join("-" + n for n in sorted(public - {"FO_MLKEM.CountH.c_h"}))
    compile_ec("Missing", f"""lemma probe (A <: {adv} {{{incomplete}}}) : true.
proof. have h := FO_MLKEM.conclusion_fo_mlkem A. trivial. qed.
""", "the module A is not allowed")
    print("Five TT locals were hidden and dropping CountH.c_h failed as expected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("libjade", type=Path, help="pinned formosa-libjade Git checkout")
    repo = parser.parse_args().libjade.resolve()
    check_sources(repo)
    with tempfile.TemporaryDirectory() as work:
        compare(repo / "proofs/mlkem", Path(work))
