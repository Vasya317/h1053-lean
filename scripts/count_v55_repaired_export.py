"""Inventory every declaration in the reconstructed V55 export using exact bytes."""

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re

from check_v55_repaired_exports import verify_v55_repaired_exports


DECLARATION = re.compile(rb'\n\{"(axiom|def|thm|opaque|quot|inductive)":')
BLOCK_SIZE = 8 * 2**20


def count(path, expected):
    counts, additions = Counter(), Counter()
    expanded = 0
    digest = sha256()
    before = path.stat()
    with path.open("rb") as stream:
        header = stream.readline()
        if json.loads(header)["meta"]["format"]["version"] != "3.1.0":
            raise ValueError("Unsupported Lean export format")
        digest.update(header)
        total, tail = len(header), b"\n"
        while block := stream.read(BLOCK_SIZE):
            digest.update(block)
            total += len(block)
            data = tail + block
            boundary = data.rfind(b"\n")
            for match in DECLARATION.finditer(data, 0, boundary + 1):
                tag = match[1].decode("ascii")
                end = data.find(b"\n", match.end(), boundary + 1)
                counts[tag] += 1
                if tag == "thm":
                    additions[tag] += 1
                    expanded += 1
                    continue
                declaration = json.loads(data[match.start() + 1:end])[tag]
                if tag == "inductive":
                    names = {row["name"] for row in declaration["types"]}
                    safety = {row["isUnsafe"] for row in declaration["types"]}
                    if (len(names) != len(declaration["types"]) or len(safety) != 1
                            or any(set(row["all"]) != names for row in declaration["types"])):
                        raise ValueError("Invalid canonical inductive group")
                    additions[tag] += safety == {False}
                    expanded += sum(len(rows) for rows in declaration.values())
                else:
                    expanded += 1
                    if tag == "def":
                        if declaration["safety"] not in ("safe", "unsafe", "partial"):
                            raise ValueError("Invalid definition safety status")
                        additions[tag] += declaration["safety"] == "safe"
                    elif tag == "quot":
                        if declaration["kind"] not in ("type", "ctor", "lift", "ind"):
                            raise ValueError("Invalid quotient record")
                        additions[tag] += declaration["kind"] == "type"
                    else:
                        additions[tag] += not declaration.get("isUnsafe", False)
            tail = data[boundary:] if boundary >= 0 else data
            if len(tail) > 32 * 2**20:
                raise ValueError("A declaration record exceeds the scan's memory bound")
            if total > expected["size_bytes"]:
                raise ValueError("The complete Solution exceeds its pinned size")
    after = path.stat()
    if tail != b"\n" or (before.st_size, before.st_mtime_ns) != (after.st_size, after.st_mtime_ns):
        raise ValueError("The complete Solution changed or ended with an unterminated record")
    actual = {"size_bytes": total, "sha256": digest.hexdigest()}
    if actual != expected:
        raise ValueError("The complete Solution does not match the recorded size and SHA-256")
    return {"input": actual, "declaration_records": dict(sorted(counts.items())),
            "expected_additions": dict(sorted(additions.items())), "expected_lean4lean_final_count": sum(additions.values()),
            "expected_con_final_count": sum(counts.values()), "expected_nanoda_final_count": expanded}


def main(solution, receipt):
    transfer = verify_v55_repaired_exports(receipt)
    result = count(solution, transfer["exports"]["solution"])
    result.update(assembly_sha256=transfer["assembly_sha256"], scope="Declaration inventory only; no native checker verdict.")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("solution", type=Path)
    parser.add_argument("repair_receipt", type=Path)
    args = parser.parse_args()
    main(args.solution.resolve(strict=True), args.repair_receipt.resolve(strict=True))
