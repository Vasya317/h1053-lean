"""Check the exact Challenge exports for dependence on their published proofs."""

import argparse
from collections import defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import tarfile

from verify import sha



DECLARATION = re.compile(rb'^\{"(?:axiom|def|opaque|thm|quot|inductive)":')


def names_in_declaration(record):
    (kind, body), = record.items()
    if kind == "inductive":
        return [entry["name"] for field in ("types", "ctors", "recs") for entry in body[field]]
    return [body["name"]]


def inspect(stream, expected, published, wrappers):
    digest = sha256()
    size = 0
    names = {0: ()}
    found = {}
    prohibited = {tuple(name.split(".")) for name in published}
    targets = {tuple(name.split(".")): name for name in wrappers}
    for line in stream:
        digest.update(line)
        size += len(line)
        if line.startswith(b'{"in":'):
            row = json.loads(line)
            part = row.get("str", row.get("num"))
            name = (*names[part["pre"]], part.get("str", part.get("i")))
            if name in prohibited:
                raise ValueError(f"Published proof name occurs in the Challenge: {'.'.join(name)}")
            if row["in"] in names:
                raise ValueError("Duplicate exported name index")
            names[row["in"]] = name
        elif DECLARATION.match(line):
            row = json.loads(line)
            for index in names_in_declaration(row):
                if names[index] in targets:
                    target = targets[names[index]]
                    if target in found:
                        raise ValueError(f"Duplicate Challenge wrapper declaration: {target}")
                    found[target] = next(iter(row))
    observed = {"size_bytes": size, "sha256": digest.hexdigest()}
    if observed != {key: expected[key] for key in observed}:
        raise ValueError("The Challenge export differs from its pinned size or SHA-256")
    if set(found) != set(wrappers) or any(kind not in {"thm", "axiom"} for kind in found.values()):
        raise ValueError(f"Missing or unrecognized Challenge wrapper declarations: {found}")
    return {**observed, "wrapper_declarations": found, "excluded_published_proofs": sorted(published)}


def inspect_archive(path, archive_sha, *args):
    if sha(path) != archive_sha:
        raise ValueError(f"The pinned proof archive changed: {path.name}")
    with tarfile.open(path, "r|gz") as archive:
        for item in archive:
            if item.name == "challenge.ndjson" and item.isfile():
                with archive.extractfile(item) as stream:
                    return inspect(stream, *args)
    raise ValueError(f"The proof archive has no Challenge member: {path.name}")


def main(repo, scratch, output):
    matrix = repo / "docs/verification/result-evidence-v1.json"
    matrix_data = matrix.read_bytes()
    declarations = json.loads(matrix_data)["declarations"]
    groups = defaultdict(dict)
    for theorem, row in declarations.items():
        if target := row.get("comparison_targets"):
            groups[target["config"]][theorem] = target
    if len(groups) != 14 or sum(map(len, groups.values())) != 15:
        raise ValueError("Different H1053 Challenge inventory")

    bundles = scratch / "linux-comparator-bundles-v2/BUNDLES.json"
    attempt = repo / "docs/verification/theorem-1-2-export-attempt-v1.json"
    public = scratch / "public-theorem-1-1-export-recheck-v1.json"
    public_inputs = json.loads(public.read_bytes())
    fixed_attempt = json.loads(attempt.read_bytes())
    mixed_target, = groups["comparator/archived/mixed-b9.json"].items()
    if (fixed_attempt["archived_declaration"], fixed_attempt["comparison_target"]) != (
            mixed_target[0], mixed_target[1]["theorem"]):
        raise ValueError("The historical V55 Challenge refers to a different proof target")
    inputs = {"comparator.json": (scratch / "public-theorem-1-1-proof-exports.tar.gz",
                                   public_inputs["archive_sha256"], public_inputs["exports"]["challenge"], public),
              "comparator/archived/mixed-b9.json": (scratch / "mixed-b9-no-ir-challenge/challenge.ndjson",
                                                      None, fixed_attempt["export"]["challenge"], attempt)}
    for row in json.loads(bundles.read_bytes())["bundles"]:
        receipt = repo / row["receipt"]
        if sha(receipt) != row["receipt_sha256"]:
            raise ValueError(f"The native replay receipt changed: {receipt.name}")
        recorded = json.loads(receipt.read_bytes())
        config = recorded["config"]
        if config in inputs or set(recorded["published_declarations"]) != groups[config].keys():
            raise ValueError(f"The native replay covers a different Challenge target: {config}")
        inputs[config] = (bundles.parent / row["file"], row["sha256"], recorded["exports"]["challenge"], receipt)
    if inputs.keys() != groups.keys():
        raise ValueError("Missing a configured Challenge export")

    rows = {}
    for config, targets in sorted(groups.items()):
        source = repo / config
        source_sha = sha(source)
        wrappers = [target["theorem"] for target in targets.values()]
        cfg = json.loads(source.read_bytes())
        if (any(target["config_sha256"] != source_sha for target in targets.values())
                or set(wrappers) != set(cfg["theorem_names"]) or len(set(wrappers)) != len(wrappers)):
            raise ValueError(f"Different comparison target configuration: {config}")
        archive, archive_sha, export, receipt = inputs[config]
        if archive_sha and any(declarations[theorem]["proof_exports"]["challenge"]["sha256"] != export["sha256"]
                               for theorem in targets):
            raise ValueError(f"The Challenge hash differs from the evidence matrix: {config}")
        if archive_sha:
            observed = inspect_archive(archive, archive_sha, export, targets, wrappers)
        else:
            with archive.open("rb") as stream:
                observed = inspect(stream, export, targets, wrappers)
        rows[config] = {"config_sha256": source_sha, "input_receipt_sha256": sha(receipt), **observed}
        print(f"PASS: {config}, {len(wrappers)} exact wrappers and no named published proof", flush=True)
    result = {"scope": "Exact Challenge payloads and absence of the corresponding published proof names",
              "matrix_sha256": sha256(matrix_data).hexdigest(), "bundle_roster_sha256": sha(bundles),
              "challenge_exports": len(rows), "comparison_targets": sum(map(len, groups.values())),
              "records": rows}
    with output.open("x", encoding="utf-8", newline="\n") as stream:
        stream.write(json.dumps(result, indent=2) + "\n")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    for key in ("repo", "scratch", "output"):
        cli.add_argument(key, type=Path)
    args = cli.parse_args()
    main(args.repo.resolve(strict=True), args.scratch.resolve(strict=True), args.output.resolve())
