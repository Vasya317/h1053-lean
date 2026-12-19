"""Reproduce the exact repaired Theorem 1.2 Solution export from its retained predecessor."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import tempfile


SCHEMA = "h1053-v55-transport-export-repair-v1"


def canonical(record):
    return json.dumps(record, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def digest(raw):
    return sha256(raw).hexdigest()


def check_pin(pin):
    if (type(pin["size_bytes"]) is not int or pin["size_bytes"] <= 0
            or not re.fullmatch(r"[a-f0-9]{64}", pin["sha256"])):
        raise ValueError("Invalid export size or SHA-256")


def validate_patch(patch):
    if patch["schema"] != SCHEMA:
        raise ValueError("Unsupported V55 repair receipt")
    for pin in (patch["original_solution"], patch["exports"]["solution"], patch["exports"]["challenge"]):
        check_pin(pin)
    old_next = patch["original_next_expression_id"]
    new_next = patch["repaired_next_expression_id"]
    if type(old_next) is not int or old_next <= 0 or new_next != old_next + 4:
        raise ValueError("Unexpected repaired expression range")
    primitives = {}
    for row in patch["new_expressions"]:
        if set(row) != {"app", "ie"} or set(row["app"]) != {"fn", "arg"}:
            raise ValueError("Only exact application expressions may be appended")
        identifier = row["ie"]
        if type(identifier) is not int or identifier in primitives:
            raise ValueError("Duplicate or invalid new expression index")
        if any(type(value) is not int or not 0 <= value < old_next for value in row["app"].values()):
            raise ValueError("A new application refers outside the original expression range")
        primitives[identifier] = row
    if list(primitives) != list(range(old_next, new_next)):
        raise ValueError("New expression indices differ from the repaired assembly")

    replaced, fresh, names, references = set(), [], set(), set()
    for entry in patch["replaced_definitions"]:
        before, after = entry["original"], entry["repaired"]
        if set(before) != {"def"} or set(after) != {"def"}:
            raise ValueError("The repair changes a non-definition declaration")
        old_def, new_def = before["def"], after["def"]
        identifier = entry["name_id"]
        if (type(identifier) is not int or identifier in names or old_def["name"] != identifier
                or new_def["name"] != identifier):
            raise ValueError("The definition identity changes or appears twice")
        if {key: value for key, value in old_def.items() if key != "value"} != {
                key: value for key, value in new_def.items() if key != "value"}:
            raise ValueError("The definition signature or metadata changes")
        reference = new_def["value"]
        if reference in references or reference not in primitives or primitives[reference]["app"]["fn"] != old_def["value"]:
            raise ValueError("The repaired definition is not the bound extra application of its old value")
        old_row, new_row = canonical(before), canonical(after)
        if digest(old_row) != entry["original_row_sha256"] or digest(new_row) != entry["repaired_row_sha256"]:
            raise ValueError("A declaration row hash differs")
        names.add(identifier)
        references.add(reference)
        replaced.add(old_row + b"\n")
        fresh.append(new_row + b"\n")
    if len(replaced) != 4 or references != set(primitives):
        raise ValueError("The repair must cover exactly four definitions and four new applications")
    return replaced, [canonical(row) + b"\n" for row in primitives.values()] + fresh


def reproduce(original, patch, output):
    replaced, appended = validate_patch(patch)
    if output.exists():
        raise FileExistsError(output)
    if not output.parent.is_dir():
        raise FileNotFoundError(output.parent)
    old_pin, new_pin = patch["original_solution"], patch["exports"]["solution"]
    if original.stat().st_size != old_pin["size_bytes"]:
        raise ValueError("The original Solution size differs")
    seen = set()
    old_hash, new_hash = sha256(), sha256()
    old_size = new_size = 0
    temporary = None
    try:
        with original.open("rb", buffering=2**20) as source, tempfile.NamedTemporaryFile(
                mode="wb", prefix=output.name + ".", suffix=".partial", dir=output.parent,
                delete=False, buffering=2**20) as target:
            temporary = Path(target.name)
            for raw in source:
                old_hash.update(raw)
                old_size += len(raw)
                if raw in replaced:
                    if raw in seen:
                        raise ValueError("A replaced original row occurs more than once")
                    seen.add(raw)
                else:
                    target.write(raw)
                    new_hash.update(raw)
                    new_size += len(raw)
            if seen != replaced or {"size_bytes": old_size, "sha256": old_hash.hexdigest()} != old_pin:
                raise ValueError("The original complete Solution or the four replacement rows differ")
            for raw in appended:
                target.write(raw)
                new_hash.update(raw)
                new_size += len(raw)
        actual = {"size_bytes": new_size, "sha256": new_hash.hexdigest()}
        if actual != new_pin:
            raise ValueError("The reconstructed complete Solution does not match the repaired export")
        os.link(temporary, output)
        temporary.unlink()
        temporary = None
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    print(f"PASS: original Solution SHA-256 {old_pin['sha256']}")
    print(f"PASS: four exact definition replacements and four application expressions")
    print(f"PASS: repaired Solution SHA-256 {new_pin['sha256']}, {new_pin['size_bytes']} bytes")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("original_solution", type=Path)
    parser.add_argument("repair_receipt", type=Path)
    parser.add_argument("repaired_solution", type=Path)
    args = parser.parse_args()
    reproduce(args.original_solution, json.loads(args.repair_receipt.read_bytes()), args.repaired_solution)


if __name__ == "__main__":
    main()
