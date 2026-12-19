"""List axiom records in the exact Theorem 1.2 Solution export."""

import argparse
from array import array
import hashlib
import json
import os
from pathlib import Path
import re

from check_v55_native_receipt import CONFIG, verify_v55_exports
from verify import ROOT, sha


TRANSFER = ROOT / "docs/verification/theorem-1-2-v55-exports-v1.json"
NAME_INDEX = re.compile(rb'^\{"in":([0-9]+),')
SCOPE = "Inventory of canonical axiom records only. No kernel, reachability, or Comparator verdict."


def load_name(stream, names, index):
    parts = []
    while index:
        if type(index) is not int or not 0 < index < len(names):
            raise ValueError(f"Unknown exported name index: {index}")
        stream.seek(names[index])
        record = json.loads(stream.readline())
        if record["in"] != index or len(record) != 2:
            raise ValueError(f"Different name at export index {index}")
        tag = "str" if "str" in record else "num"
        value = record[tag]
        part = value["str" if tag == "str" else "i"]
        if (type(part) is not (str if tag == "str" else int)
                or type(value["pre"]) is not int or not 0 <= value["pre"] < index):
            raise ValueError(f"Invalid exported name prefix or segment: {index}")
        parts.append(part)
        index = value["pre"]
    return tuple(reversed(parts))


def scan(path, expected, permitted):
    names = array("Q", [0])
    digest = hashlib.sha256()
    axioms = []
    with path.open("rb") as stream:
        before = os.fstat(stream.fileno())
        header = stream.readline()
        if json.loads(header)["meta"]["format"]["version"] != "3.1.0":
            raise ValueError("Unsupported Lean export format")
        digest.update(header)
        offset = len(header)
        for line in stream:
            digest.update(line)
            if not line.startswith(b'{"'):
                raise ValueError(f"Expected a canonical NDJSON object at byte {offset}")
            if line.startswith(b'{"in"'):
                name = NAME_INDEX.match(line)
                if not name or int(name[1]) != len(names):
                    raise ValueError(f"Unexpected name index at byte {offset}")
                names.append(offset)
            elif line.startswith(b'{"axiom"'):
                record = json.loads(line)
                index = record["axiom"]["name"]
                if set(record) != {"axiom"} or type(index) is not int or not 0 < index < len(names):
                    raise ValueError(f"Unexpected axiom record at byte {offset}")
                axioms.append((index, offset))
            offset += len(line)
        actual = {"size_bytes": offset, "sha256": digest.hexdigest()}
        if actual != expected:
            raise ValueError("The complete Solution stream differs from the sealed bytes")
        rows = []
        seen = set()
        for index, offset in axioms:
            parts = load_name(stream, names, index)
            if parts in seen:
                raise ValueError(f"Duplicate export axiom: {parts}")
            seen.add(parts)
            rows.append({"segments": list(parts), "byte_offset": offset, "permitted": parts in permitted})
        after = os.fstat(stream.fileno())
        if (before.st_size, before.st_mtime_ns, before.st_ctime_ns) != (
            after.st_size, after.st_mtime_ns, after.st_ctime_ns
        ):
            raise ValueError("The Solution changed during the axiom inventory")
    return {"input": actual, "name_records": len(names) - 1, "axioms": rows,
            "all_exported_axioms_permitted": all(row["permitted"] for row in rows), "scope": SCOPE}


def main(path):
    transfer = verify_v55_exports(TRANSFER)
    config = ROOT / CONFIG
    permitted = {tuple(name.split(".")) for name in json.loads(config.read_bytes())["permitted_axioms"]}
    report = scan(path, transfer["exports"]["solution"], permitted)
    report.update(member="solution", assembly_sha256=transfer["assembly_sha256"], config_sha256=sha(config))
    print(json.dumps(report, indent=2))
    return int(not report["all_exported_axioms_permitted"])


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("solution", type=Path)
    raise SystemExit(main(cli.parse_args().solution))
