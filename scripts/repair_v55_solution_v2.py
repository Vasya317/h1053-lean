"""Reconstruct the six-row V55 repair directly from the original full Solution."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import tempfile

from repair_v55_solution import canonical, check_pin, digest, validate_patch


SCHEMA = "h1053-v55-transport-export-repair-v2"


def validate_rank_patch(first, second):
    if second["schema"] != SCHEMA:
        raise ValueError("Unsupported two-stage V55 repair receipt")
    for pin in (second["original_solution"], second["predecessor_solution"], *second["exports"].values()):
        check_pin(pin)
    if (second["original_solution"] != first["original_solution"]
            or second["predecessor_solution"] != first["exports"]["solution"]
            or second["exports"]["challenge"] != first["exports"]["challenge"]):
        raise ValueError("The two repair stages bind different exports")
    old_next = second["original_next_expression_id"]
    new_next = second["repaired_next_expression_id"]
    if old_next != first["repaired_next_expression_id"] or new_next != old_next + 10:
        raise ValueError("The second repair has an unexpected application index range")
    expressions = {}
    for row in second["new_expressions"]:
        if set(row) != {"ie", "app"} or set(row["app"]) != {"fn", "arg"}:
            raise ValueError("The second repair may only add exact application expressions")
        identifier = row["ie"]
        if type(identifier) is not int or identifier in expressions:
            raise ValueError("Duplicate or invalid new application index")
        if any(type(value) is not int or not 0 <= value < identifier for value in row["app"].values()):
            raise ValueError("A new application refers to an invalid expression")
        expressions[identifier] = row
    if list(expressions) != list(range(old_next, new_next)):
        raise ValueError("The exact second-stage application indices differ")

    replaced, fresh, names = set(), [], set()
    reached = set()
    for row in second["replaced_theorems"]:
        old, new = row["original"], row["repaired"]
        if set(old) != {"thm"} or set(new) != {"thm"}:
            raise ValueError("The second repair changes a non-theorem declaration")
        identifier = row["name_id"]
        if (type(identifier) is not int or identifier in names or old["thm"]["name"] != identifier
                or new["thm"]["name"] != identifier):
            raise ValueError("A repaired theorem identity differs")
        if {k: v for k, v in old["thm"].items() if k != "value"} != {k: v for k, v in new["thm"].items() if k != "value"}:
            raise ValueError("A repaired theorem signature differs")
        if new["thm"]["value"] not in expressions:
            raise ValueError("A repaired proof does not use a recorded new application")
        if expressions[new["thm"]["value"]]["app"]["arg"] != old["thm"]["value"]:
            raise ValueError("The exact original proof body is missing from the new wrapper application")
        pending = [new["thm"]["value"]]
        while pending:
            index = pending.pop()
            if index in expressions and index not in reached:
                reached.add(index)
                pending.extend(expressions[index]["app"].values())
        before, after = canonical(old), canonical(new)
        if digest(before) != row["original_row_sha256"] or digest(after) != row["repaired_row_sha256"]:
            raise ValueError("A repaired theorem row hash differs")
        names.add(identifier)
        replaced.add(before + b"\n")
        fresh.append(after + b"\n")
    if len(replaced) != 2 or reached != set(expressions):
        raise ValueError("The recorded rank repairs or application dependencies are incomplete")
    return replaced, [canonical(row) + b"\n" for row in expressions.values()] + fresh


def reproduce(original, first_path, second_path, output):
    first_bytes, second_bytes = first_path.read_bytes(), second_path.read_bytes()
    first, second = json.loads(first_bytes), json.loads(second_bytes)
    if digest(first_bytes) != second["predecessor_repair_receipt_sha256"]:
        raise ValueError("The first exact repair receipt differs")
    first_removed, first_added = validate_patch(first)
    second_removed, second_added = validate_rank_patch(first, second)
    if first_removed & second_removed:
        raise ValueError("The two repairs unexpectedly replace the same original row")
    if output.exists():
        raise FileExistsError(output)
    if not output.parent.is_dir():
        raise FileNotFoundError(output.parent)
    old_pin, intermediate_pin, final_pin = (second["original_solution"], second["predecessor_solution"],
                                             second["exports"]["solution"])
    if original.stat().st_size != old_pin["size_bytes"]:
        raise ValueError("The original Solution size differs")
    old_hash, first_hash, final_hash = sha256(), sha256(), sha256()
    old_size = first_size = final_size = 0
    seen = set()
    all_removed = first_removed | second_removed
    temporary = None
    try:
        with original.open("rb", buffering=2**20) as source, tempfile.NamedTemporaryFile(
                mode="wb", prefix=output.name + ".", suffix=".partial", dir=output.parent,
                delete=False, buffering=2**20) as target:
            temporary = Path(target.name)
            for raw in source:
                old_hash.update(raw)
                old_size += len(raw)
                if raw not in first_removed:
                    first_hash.update(raw)
                    first_size += len(raw)
                if raw in all_removed:
                    if raw in seen:
                        raise ValueError("An exact original replacement occurs twice")
                    seen.add(raw)
                else:
                    target.write(raw)
                    final_hash.update(raw)
                    final_size += len(raw)
            if seen != all_removed or {"size_bytes": old_size, "sha256": old_hash.hexdigest()} != old_pin:
                raise ValueError("The complete original Solution or replaced declarations differ")
            for raw in first_added:
                first_hash.update(raw)
                first_size += len(raw)
                target.write(raw)
                final_hash.update(raw)
                final_size += len(raw)
            if {"size_bytes": first_size, "sha256": first_hash.hexdigest()} != intermediate_pin:
                raise ValueError("The intermediate four-definition repair differs")
            for raw in second_added:
                target.write(raw)
                final_hash.update(raw)
                final_size += len(raw)
        actual = {"size_bytes": final_size, "sha256": final_hash.hexdigest()}
        if actual != final_pin:
            raise ValueError("The reconstructed Solution differs from the final complete export")
        os.link(temporary, output)
        temporary.unlink()
        temporary = None
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)
    print(f"PASS: original Solution SHA-256 {old_pin['sha256']}")
    print(f"PASS: first four-definition repair SHA-256 {intermediate_pin['sha256']}")
    print("PASS: two exact theorem body replacements and ten application expressions")
    print(f"PASS: final repaired Solution SHA-256 {final_pin['sha256']}, {final_pin['size_bytes']} bytes")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("original_solution", "first_receipt", "second_receipt", "final_solution"):
        parser.add_argument(argument, type=Path)
    args = parser.parse_args()
    reproduce(args.original_solution, args.first_receipt, args.second_receipt, args.final_solution)


if __name__ == "__main__":
    main()
