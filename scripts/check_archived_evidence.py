"""Verify the published archive's axiom rows for the 41 numbered Lean declarations."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
from zipfile import ZipFile

from verify import AXIOMS, ROOT, sha, unique_roots


def check(archive, exports=None):
    docs = ROOT / "docs"
    index = docs / "numbered-results.json"
    release = json.loads((ROOT / "release.json").read_bytes())
    if archive.stat().st_size != release["archive"]["size"] or sha(archive) != release["archive"]["sha256"]:
        raise ValueError("The reconstructed release does not match the Zenodo-bound pin")
    with ZipFile(archive) as source:
        names = source.namelist()
        if names.count("lean-axioms.json") != 1 or names.count("numbered-results.json") != 1:
            raise ValueError("The release must contain one axiom list and one result index")
        raw = source.read("lean-axioms.json")
        if index.read_bytes() != source.read("numbered-results.json"):
            raise ValueError("The published result index differs from the companion")
    axioms = json.loads(raw)
    if axioms["source_zip_sha256"].lower() != release["lean_sha256"]:
        raise ValueError("The archived axiom list names a different Lean source")
    rows = {r["declaration"]: r["axioms"] for r in axioms["roots"]}
    if len(axioms["roots"]) != len(rows) or len(rows) != axioms["root_count"]:
        raise ValueError("The archived axiom list contains ambiguous declarations")
    selected = {name: rows[name] for name in sorted(unique_roots(index))}
    for name, used in selected.items():
        extra = set(used) - AXIOMS
        if extra:
            raise ValueError(f"{name}: disallowed archived axioms {sorted(extra)}")
    result = {"archive_sha256": release["archive"]["sha256"],
              "archived_axiom_list_sha256": sha256(raw).hexdigest(),
              "archive_root_count": len(rows), "archived_axioms": selected}
    if exports is not None:
        hosted = json.loads((docs / "verification/theorem-1-1-hosted-comparator-v1.json").read_bytes())
        local = json.loads((docs / "verification/theorem-1-1-statement-match-v1.json").read_bytes())
        for kind, expected in local["exports"].items():
            path = exports / (kind + ".ndjson")
            if (path.stat().st_size != expected["size_bytes"] or sha(path) != expected["sha256"]
                    or expected["sha256"] != hosted[kind + "_sha256"]):
                raise ValueError(f"Theorem 1.1 {kind} export does not match both receipts")
        result["theorem_1_1_exports"] = local["exports"]
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("archive", type=Path)
    cli.add_argument("--theorem-1-1-exports", type=Path, help="Directory holding the extracted public export pair")
    args = cli.parse_args()
    print(json.dumps(check(args.archive, args.theorem_1_1_exports), indent=2))
