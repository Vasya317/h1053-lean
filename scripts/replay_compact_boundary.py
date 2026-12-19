"""Replay the archived boundary with each finite row checked by the Lean kernel."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess

from verify import AXIOMS, ROOT, TRACE, sha


MODULE = "PublicationFormalization/H1053/F05B5BoundaryCoverReplay"
DECLARATIONS = [
    "PublicationFormalization.H1053." + name for name in (
        "f05B5BoundaryCoverCounts", "f05B5Boundary_minimalCoverRank", "f05B5Boundary_reduceCover",
    )
]
CHECKED = "private theorem checked : table.all valid = true := by decide +kernel"
OPTIONS = "set_option maxRecDepth 65536 in\nset_option maxHeartbeats 20000000 in\n"
TABLE = re.compile(r"private def table : List Entry := \[\n(.*?)\]", re.S)
ROW = re.compile(r"\((\d+), (\d+), (\d+), 0x([a-f0-9]+)\)")


def split_proof(original):
    table, = TABLE.findall(original)
    rows = ROW.findall(table)
    if len(rows) != 18 or ROW.sub("", table).replace(",", "").strip() or original.count(OPTIONS + CHECKED) != 1:
        raise ValueError("The archived boundary has a different decision clause or row inventory")
    names = [f"checkedRow{index:02}" for index in range(len(rows))]
    shared = [
        f"{OPTIONS}private theorem {name} : valid ({a}, {b}, {seed}, 0x{pivots}) = true := by decide +kernel"
        for name, (a, b, seed, pivots) in zip(names, rows, strict=True)
    ]
    shared.append("private theorem checked : table.all valid = true := by\n"
                  "  simp only [table, List.all_cons, List.all_nil, Bool.true_and,\n"
                  f"    {', '.join(names[:9])},\n"
                  f"    {', '.join(names[9:])}]")
    return (original.replace(OPTIONS + CHECKED, "\n\n".join(shared))
            + "\n" + "".join(f"#print axioms {name}\n" for name in DECLARATIONS))


def replay(workspace, output, lean):
    docs = ROOT / "docs/verification"
    recorded = json.loads((docs / "compact-boundary-split-v1.json").read_bytes())
    retained = json.loads((docs / "compact-retained-boundary-v1.json").read_bytes())["retained_boundary"]
    source = workspace / retained["source"]
    if sha(source) != retained["source_sha256"]:
        raise ValueError("The boundary source differs from the archived bytes")
    for name in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
        if (ROOT / name).read_bytes() != (workspace / name).read_bytes():
            raise ValueError(f"The prepared workspace differs in {name}")
    project_lib = workspace / ".lake/build/lib/lean"
    old_object = project_lib / (MODULE + ".olean")
    for suffix in (".olean", ".olean.server", ".olean.private"):
        member = MODULE + suffix
        if sha(project_lib / member) != retained["members"][member]:
            raise ValueError(f"Different retained object member: {member}")
    libs = [project_lib]
    for entry in json.loads((workspace / "lake-manifest.json").read_bytes())["packages"]:
        checkout = workspace / ".lake/packages" / entry["name"]
        revision = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
        modified = subprocess.check_output(["git", "-C", checkout, "status", "--porcelain"], text=True)
        if revision != entry["rev"] or modified:
            raise ValueError(f"Different retained dependency: {entry['name']}")
        lib = checkout / ".lake/build/lib/lean"
        if lib.exists():
            libs.append(lib)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, libs)), LEAN_NUM_THREADS="1", LEAN_ABORT_ON_PANIC="1")
    version = subprocess.check_output([lean, "--version"], cwd=workspace, env=env, text=True).strip()
    if "version 4.36.0," not in version or "commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9," not in version:
        raise ValueError(f"Different Lean compiler: {version}")
    output.mkdir()
    generated = output / "source" / retained["source"]
    generated.parent.mkdir(parents=True)
    generated.write_text(split_proof(source.read_text(encoding="utf-8-sig")), encoding="utf-8", newline="\n")
    if sha(generated) != recorded["derived_source_sha256"]:
        raise ValueError("The generated split source differs from the recorded bytes")
    rebuilt = output / "lib" / (MODULE + ".olean")
    rebuilt.parent.mkdir(parents=True)
    driver = Path(__file__).with_name("compare-boundary-types.lean")
    args = [lean, "-j1", "--trust=0", "-DwarningAsError=true", "-DElab.async=false"]
    print(f"Archived source SHA-256: {sha(source)}", flush=True)
    print(f"Derived split source SHA-256: {sha(generated)}", flush=True)
    run = subprocess.run([*args, "--root=" + str(output / "source"), "-o", rebuilt, generated],
                         cwd=workspace, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
    print(run.stdout, end="", flush=True)
    run.check_returncode()
    rows = TRACE.findall(run.stdout)
    axioms = {name: sorted(a.strip() for a in raw.split(",") if a.strip()) for name, raw in rows}
    if len(rows) != len(DECLARATIONS) or axioms != recorded["observed_axioms"] or any(
            set(row) - AXIOMS for row in axioms.values()):
        raise ValueError("Different boundary axiom reports")
    subprocess.run([*args, "--run", driver, old_object, rebuilt, *DECLARATIONS],
                   cwd=driver.parent, env=env, check=True)
    print("PASS: 18 boundary rows, two theorem types and one definition body", flush=True)
    print(json.dumps({file.name: sha(file) for file in (
        rebuilt, rebuilt.with_suffix(".olean.server"), rebuilt.with_suffix(".olean.private"),
    )}, sort_keys=True), flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("workspace", type=Path, help="Prepared compact checkout with the hash-pinned retained boundary object")
    cli.add_argument("output", type=Path, help="Fresh output directory")
    cli.add_argument("--lean", default="lean", help="Lean 4.36.0 executable")
    args = cli.parse_args()
    replay(args.workspace.resolve(strict=True), args.output.resolve(), args.lean)
