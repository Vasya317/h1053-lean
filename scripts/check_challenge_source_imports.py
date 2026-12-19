"""Parse the exact Challenge import closures with the pinned Lean frontend."""

import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

from verify import sha


EXTERNAL = {"Init", "Lean", "Std", "Mathlib", "Batteries", "Aesop", "Qq", "Plausible",
            "LeanSearchClient", "ImportGraph", "ProofWidgets"}


def parse_headers(lean, paths):
    raw = subprocess.check_output([lean, "--deps-json", "--stdin"],
                                  input="".join(f"{path.as_posix()}\n" for path in paths).encode("utf-8"))
    results = json.loads(raw)["imports"]
    if len(results) != len(paths):
        raise ValueError("Lean did not return one header per supplied source file")
    headers = []
    for path, result in zip(paths, results, strict=True):
        if result["errors"] or "result" not in result:
            raise ValueError(f"Lean could not parse {path.name}: {result['errors']}")
        headers.append({row["module"] for row in result["result"]["imports"]})
    return headers


def check_one(repo, revision, archive, members, lean, scratch, source, forbidden, cache):
    queue = {("review", source)}
    visited = set()
    external = set()
    with TemporaryDirectory(prefix="challenge-header-", dir=scratch) as staged:
        staged = Path(staged)
        while queue:
            pending = sorted(queue - cache.keys())
            copies = []
            for label, relative in pending:
                path = staged / f"{len(cache) + len(copies):04d}.lean"
                if label == "archive":
                    raw = archive.read(relative)
                    spec = members[relative]
                    if len(raw) != spec["size"] or sha256(raw).hexdigest() != spec["sha256"].lower():
                        raise ValueError(f"Archive source digest differs: {relative}")
                else:
                    raw = (repo / relative).read_bytes()
                    if raw != subprocess.check_output(["git", "-C", repo, "show", f"{revision}:{relative}"]):
                        raise ValueError(f"Review source differs from the exact Git checkout: {relative}")
                path.write_bytes(raw)
                copies.append(path)
            if copies:
                parsed = parse_headers(lean, copies)
                for key, path, names in zip(pending, copies, parsed, strict=True):
                    cache[key] = {"sha256": sha(path), "imports": sorted(names)}
            visited.update(queue)
            next_queue = set()
            for label, relative in sorted(queue):
                for module in cache[label, relative]["imports"]:
                    import_path = module.replace(".", "/") + ".lean"
                    if import_path in forbidden:
                        raise ValueError(f"{source} imports published proof source {import_path} through {relative}")
                    if import_path in members:
                        next_queue.add(("archive", import_path))
                    elif module.split(".", 1)[0] in EXTERNAL:
                        external.add(module)
                    elif label == "review":
                        sibling = (Path(relative).parent / import_path).as_posix()
                        if not (repo / sibling).is_file():
                            raise ValueError(f"Unresolved first-party import in {relative}: {module}")
                        next_queue.add(("review", sibling))
                    else:
                        raise ValueError(f"Unresolved first-party archive import in {relative}: {module}")
            queue = next_queue - visited
    return {"challenge": source, "excluded_sources": sorted(forbidden),
            "closure": {f"{label}/{relative}": cache[label, relative] for label, relative in sorted(visited)},
            "external_imports": sorted(external)}


def main(repo, archive_path, lean, output):
    revision = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], encoding="utf-8").strip()
    bin_pin = repo / "docs/verification/theorem-9-5-native-proof-replay-v1.json"
    pinned_runtime = json.loads(bin_pin.read_bytes())
    lean_sha = sha(lean)
    lean_version = subprocess.check_output([lean, "--version"], encoding="utf-8").strip()
    if lean_sha != pinned_runtime["binary_sha256"][lean.name] or lean_version != pinned_runtime["lean_version"]:
        raise ValueError("The installed Lean frontend differs from the pinned runtime")
    scope = repo / "docs/verification/published-archive-scope-v1.json"
    pin = json.loads(scope.read_bytes())["lean_archive"]
    if sha(archive_path) != pin["sha256"]:
        raise ValueError("Wrong published Lean archive SHA-256")
    matrix_data = (repo / "docs/verification/result-evidence-v1.json").read_bytes()
    matrix = json.loads(matrix_data)
    groups = defaultdict(list)
    for row in matrix["declarations"].values():
        if target := row.get("comparison_targets"):
            groups[target["config"]].append((target, row["source_locator"]))
    if len(groups) != 14 or sum(map(len, groups.values())) != 15:
        raise ValueError("Unexpected Challenge source inventory")
    probes = {}
    cache = {}
    with ZipFile(archive_path) as archive:
        raw = archive.read(pin["manifest"])
        if sha256(raw).hexdigest() != pin["manifest_sha256"]:
            raise ValueError("Wrong published Lean manifest SHA-256")
        members = json.loads(raw)["files"]
        for config, rows in sorted(groups.items()):
            config_sha = sha(repo / config)
            modules = {target["challenge_module"] for target, _ in rows if target["config_sha256"] == config_sha}
            if len(modules) != 1 or any(t["config_sha256"] != config_sha for t, _ in rows):
                raise ValueError(f"Wrong Challenge config: {config}")
            module, = modules
            module_path = module.replace(".", "/") + ".lean"
            candidates = {Path(module_path), Path(config).parent / module_path}
            source, = (path.as_posix() for path in candidates if (repo / path).is_file())
            excluded = {loc["file"]: loc["sha256"].lower() for _, loc in rows}
            if any(members[file]["sha256"].lower() != expected for file, expected in excluded.items()):
                raise ValueError(f"Published proof source identity differs: {config}")
            probe = check_one(repo, revision, archive, members, lean, output.parent, source, excluded, cache)
            probes[config] = {"config_sha256": config_sha, **probe}
            print(f"PASS: {config}, {len(probe['closure'])} first-party files and no proof-source import", flush=True)
    record = {"scope": "Lean-parsed transitive first-party imports of the configured Challenge sources",
              "archive_sha256": pin["sha256"], "manifest_sha256": pin["manifest_sha256"],
              "matrix_sha256": sha256(matrix_data).hexdigest(), "review_revision": revision,
              "lean_sha256": lean_sha, "lean_version": lean_version,
              "parser": ["lean", "--deps-json", "--stdin"], "challenge_source_graphs": probes}
    with output.open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(json.dumps(record, indent=2) + "\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("repo", "archive", "lean", "output"):
        cli.add_argument(key, type=Path)
    args = cli.parse_args()
    main(args.repo.resolve(strict=True), args.archive.resolve(strict=True),
         args.lean.resolve(strict=True), args.output.resolve())
