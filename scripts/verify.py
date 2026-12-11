"""Verify exact published Lean roots. Python 3.11+."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)+")
AXIOMS = {"Classical.choice", "Quot.sound", "propext"}
TRACE = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$", re.M)
SMOKE_MODULES = {
    "PublicationFormalization.H1053.GradedRankToHilbert",
    "PublicationFormalization.H1053.MonomialPerfectPairingManuscript",
}


def unique_roots(index):
    rows = json.loads(index.read_bytes())["results"]
    roots = {}
    if len(rows) != 32 or len({row["label"] for row in rows}) != 32:
        raise ValueError("Expected 32 distinct article results")
    for row in rows:
        for entry in row["lean_declarations"]:
            name, path = entry["name"], entry["file"]
            if not NAME.fullmatch(name) or not path.endswith(".lean"):
                raise ValueError(f"Invalid declaration: {entry}")
            module = path[:-5].replace("/", ".")
            if not NAME.fullmatch(module) or not module.startswith("PublicationFormalization."):
                raise ValueError(f"Invalid module: {path}")
            if roots.setdefault(name, entry) != entry:
                raise ValueError(f"Inconsistent locators for {name}")
    if len(roots) != 41:
        raise ValueError("Expected 41 unique named proof roots")
    return roots


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def result_roots(index, label):
    roots = unique_roots(index)
    matches = [row for row in json.loads(index.read_bytes())["results"] if row["label"] == label]
    if len(matches) != 1:
        raise ValueError(f"Unknown article result: {label!r}; use a label from docs/RESULTS.md")
    return {entry["name"]: roots[entry["name"]] for entry in matches[0]["lean_declarations"]}


def verify(project, full=False, bootstrap=False, by_roots=False, smoke=False, result=None):
    index = ROOT / "docs" / "numbered-results.json"
    roots = unique_roots(index) if result is None else result_roots(index, result)
    inventory = json.loads((ROOT / "docs" / "compact-sources.json").read_bytes())["files"]
    if not full:
        actual = {p.relative_to(project).as_posix() for p in (project / "PublicationFormalization").rglob("*.lean")}
        if actual != set(inventory):
            raise ValueError("Compact source file set drift")
        for file, expected in inventory.items():
            if sha(project / file) != expected:
                raise ValueError(f"Published compact source mismatch: {file}")
        roots = {name: entry for name, entry in roots.items() if entry["file"] in inventory}
        if smoke:
            roots = {name: entry for name, entry in roots.items()
                     if entry["file"][:-5].replace("/", ".") in SMOKE_MODULES}
    for entry in roots.values():
        if sha(project / entry["file"]).lower() != entry["sha256"].lower():
            raise ValueError(f"Published declaration file mismatch: {entry['file']}")
    modules = sorted({entry["file"][:-5].replace("/", ".") for entry in roots.values()})
    if bootstrap:
        subprocess.run(["lake", "exe", "cache", "get"], cwd=project, check=True)
    if smoke or (full and (by_roots or result is not None)):
        targets = ["+" + module + ":olean" for module in modules]
    else:
        targets = ["PublicationFormalization"]
    subprocess.run(["lake", "build", *targets], cwd=project, check=True)
    # Keep generated verification code out of the sources and outside default Lake targets.
    check_path = project / ".lake" / "h1053-proof-roots.lean"
    imports = modules if (full or smoke) else ["PublicationFormalization"]
    check_path.write_text(
        "module\n" + "".join(f"import {m}\n" for m in imports) + "\n"
        + "".join(f"#print axioms {n}\n" for n in roots), encoding="utf-8", newline="\n",
    )
    run = subprocess.run(
        ["lake", "env", "lean", "-DwarningAsError=true", str(check_path)],
        cwd=project, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        encoding="utf-8",
    )
    print(run.stdout, end="")
    run.check_returncode()
    matches = TRACE.findall(run.stdout)
    checked = {n: set(filter(None, (a.strip() for a in raw.split(",")))) for n, raw in matches}
    if len(matches) != len(roots) or set(checked) != set(roots):
        raise ValueError("Lean axiom output did not account for every selected root")
    invalid = {n: sorted(a - AXIOMS) for n, a in checked.items() if a - AXIOMS}
    if invalid:
        raise ValueError(f"Disallowed axioms: {invalid}")
    scope = result if result is not None else "full" if full else "smoke" if smoke else "compact"
    print(f"PASS: {len(checked)} of 41 exact published declarations "
          f"({scope} scope); only permitted axioms")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full-project", type=Path, help="Extracted exact published Lean project")
    parser.add_argument("--bootstrap", action="store_true", help="Download pinned dependency caches")
    selection = parser.add_mutually_exclusive_group()
    selection.add_argument("--by-roots", action="store_true",
                           help="Build just the 41 published declarations and dependencies")
    selection.add_argument("--result", help="Build and check only the roots of an exact article label")
    parser.add_argument("--smoke", action="store_true",
                        help="Check the general rank and pairing modules without heavy certificates")
    args = parser.parse_args()
    if args.by_roots and args.full_project is None:
        parser.error("--by-roots requires --full-project")
    if args.result is not None and args.full_project is None:
        parser.error("--result requires --full-project")
    if args.smoke and args.full_project is not None:
        parser.error("--smoke only applies to the compact project")
    verify((args.full_project or ROOT).resolve(), args.full_project is not None, args.bootstrap,
           args.by_roots, args.smoke, args.result)
