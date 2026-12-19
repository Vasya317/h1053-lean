"""Import exact H1053 results and report their axiom dependencies without building."""

import argparse
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from verify import AXIOMS, ROOT, TRACE, result_roots, sha, unique_roots


def module_groups(roots):
    groups = {}
    for declaration in roots.values():
        file = declaration["file"]
        groups.setdefault(file, []).append(declaration)
    return groups


def check(project, labels, lean_path=None, compact=False, declaration_names=()):
    index = ROOT / "docs" / "numbered-results.json"
    if (project / "lean-toolchain").read_text().strip() != (ROOT / "lean-toolchain").read_text().strip():
        raise ValueError("The archived project does not use the pinned Lean toolchain")
    if declaration_names:
        published = unique_roots(index)
        roots = {name: published[name] for name in declaration_names}
    elif labels:
        roots = {}
        for label in labels:
            roots.update(result_roots(index, label))
    else:
        roots = unique_roots(index)
    if compact:
        roots = {n: entry for n, entry in roots.items() if (project / entry["file"]).is_file()}
    if not roots:
        raise ValueError("No matching archived declarations were selected")
    groups = module_groups(roots)
    for path, declarations in groups.items():
        source = project / path
        digest = sha(source).upper()
        if any(digest != entry["sha256"].upper() for entry in declarations):
            raise ValueError(f"Exact archived source hash mismatch: {path}")
    tool = [str(lean_path)] if lean_path else ["lake", "env", "lean"]
    version = subprocess.check_output([*tool, "--version"], cwd=project, encoding="utf-8").strip()
    if "Lean (version 4.36.0," not in version:
        raise ValueError(f"Unexpected Lean binary: {version}")
    print(version, flush=True)
    with TemporaryDirectory(prefix="h1053-retained-import-") as directory:
        probe = Path(directory) / "Probe.lean"
        for path, declarations in sorted(groups.items()):
            module = path.removesuffix(".lean").replace("/", ".")
            names = [entry["name"] for entry in declarations]
            body = f"module\nimport {module}\n\n"
            body += "".join(f"#print axioms {name}\n" for name in names)
            probe.write_text(body, encoding="utf-8", newline="\n")
            run = subprocess.run([*tool, "-j", "1", "--trust=0", "-DwarningAsError=true", str(probe)],
                                 cwd=project, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 encoding="utf-8")
            print(run.stdout, end="", flush=True)
            run.check_returncode()
            entries = TRACE.findall(run.stdout)
            if len(entries) != len(names) or {n for n, _ in entries} != set(names):
                raise ValueError(f"Incomplete or ambiguous axiom report for {module}")
            for name, reported in entries:
                used = {value.strip() for value in reported.split(",")} - {""}
                if used - AXIOMS:
                    raise ValueError(f"{name}: disallowed axioms {sorted(used - AXIOMS)}")
    print(f"PASS: {len(roots)} exact Lean declarations loaded from {len(groups)} retained modules.",
          flush=True)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("project", type=Path, help="Workspace holding the exact archived Lean sources")
    selection = cli.add_mutually_exclusive_group()
    selection.add_argument("--result", action="append", default=[], help="Select an exact numbered result")
    selection.add_argument("--declaration", action="append", default=[], help="Select a full Lean declaration name")
    cli.add_argument("--compact", action="store_true", help="Limit to declarations present in a compact checkout")
    cli.add_argument("--lean", type=Path, help="Use this Lean executable and the caller's LEAN_PATH")
    args = cli.parse_args()
    check(args.project.resolve(strict=True), args.result,
          args.lean.resolve(strict=True) if args.lean else None, args.compact, args.declaration)
