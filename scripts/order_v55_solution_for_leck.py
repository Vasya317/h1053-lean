"""Restore dependency order for the exact repaired V55 Solution records."""

import argparse
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from repair_v55_solution import canonical, digest, validate_patch
from repair_v55_solution_v2 import validate_rank_patch


DECLARATION = re.compile(rb'(?m)^\{"(?:axiom|def|inductive|opaque|quot|thm)":')


def complete_blocks(source, raw_hash):
    carry = b""
    while chunk := source.read(8 * 2**20):
        raw_hash.update(chunk)
        block = carry + chunk
        boundary = block.rfind(b"\n") + 1
        if boundary:
            yield block[:boundary]
        carry = block[boundary:]
    if carry:
        raise ValueError("The original export ends with an incomplete record")


def reproduce(original, first_path, second_path, receipt_path, output):
    first_bytes, second_bytes = first_path.read_bytes(), second_path.read_bytes()
    first, second = json.loads(first_bytes), json.loads(second_bytes)
    receipt = json.loads(receipt_path.read_bytes())
    if (digest(first_bytes) != second["predecessor_repair_receipt_sha256"]
            or receipt["source_sha256"] != second["exports"]["solution"]["sha256"]
            or receipt["source_bytes"] != second["exports"]["solution"]["size_bytes"]
            or receipt["assembly_sha256"] != second["final_assembly_sha256"]
            or receipt["status"] != "record_permutation_verified"):
        raise ValueError("The ordering receipt does not bind the exact two-stage repair")

    first_removed, _ = validate_patch(first)
    second_removed, _ = validate_rank_patch(first, second)
    replacement = {
        canonical(row["original"]) + b"\n": canonical(row["repaired"]) + b"\n"
        for row in first["replaced_definitions"] + second["replaced_theorems"]
    }
    if len(replacement) != 6 or set(replacement) != first_removed | second_removed:
        raise ValueError("The six exact replacement records differ")
    new_primitives = [
        canonical(row) + b"\n" for row in first["new_expressions"] + second["new_expressions"]
    ]
    if len(new_primitives) != receipt["new_primitive_count"]:
        raise ValueError("The added expression records differ")
    if original.stat().st_size != second["original_solution"]["size_bytes"]:
        raise ValueError("The original Solution size differs")
    if output.exists():
        raise FileExistsError(output)

    raw_hash = sha256()
    primitive_hash = sha256()
    unchanged_hash = sha256()
    declaration_hash = sha256()
    count = 0
    replaced = set()
    with tempfile.TemporaryDirectory(prefix="v55-ordered-", dir=output.parent) as tmp:
        primitive_path = Path(tmp) / "primitive.ndjson"
        declaration_path = Path(tmp) / "declaration.ndjson"
        with original.open("rb", buffering=2**20) as source, primitive_path.open(
                "xb", buffering=2**20) as primitives, declaration_path.open(
                "xb", buffering=2**20) as declarations:
            for block in complete_blocks(source, raw_hash):
                offset = 0
                for match in DECLARATION.finditer(block):
                    start = match.start()
                    end = block.find(b"\n", start) + 1
                    span = block[offset:start]
                    primitives.write(span)
                    primitive_hash.update(span)
                    raw = block[start:end]
                    count += 1
                    if raw in replacement:
                        if raw in replaced:
                            raise ValueError("A replaced declaration occurs twice")
                        replaced.add(raw)
                        raw = replacement[raw]
                    else:
                        unchanged_hash.update(raw)
                    declarations.write(raw)
                    declaration_hash.update(raw)
                    offset = end
                span = block[offset:]
                primitives.write(span)
                primitive_hash.update(span)
            for raw in new_primitives:
                primitives.write(raw)
                primitive_hash.update(raw)

        expected = receipt["original_order_source"]
        actual = {
            "input_sha256": raw_hash.hexdigest(),
            "primitive_sequence_sha256": primitive_hash.hexdigest(),
            "unchanged_declaration_sequence_sha256": unchanged_hash.hexdigest(),
            "all_declaration_sequence_sha256": declaration_hash.hexdigest(),
            "declaration_records": count,
            "moved_declarations": len(replaced),
        }
        if actual != expected or replaced != set(replacement):
            raise ValueError("The exact source or record sequences differ")

        with primitive_path.open("ab", buffering=2**20) as target, declaration_path.open("rb") as declarations:
            shutil.copyfileobj(declarations, target, 8*2**20)
        with primitive_path.open("rb") as final:
            final_hash = file_digest(final, "sha256").hexdigest()
        if (primitive_path.stat().st_size != receipt["output_bytes"]
                or final_hash != receipt["output_sha256"]):
            raise ValueError("The ordered Solution differs from the checked export")
        os.link(primitive_path, output)
    print(f"PASS: ordered Solution SHA-256 {final_hash}, {count} declaration records")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("original_solution", "first_receipt", "second_receipt", "ordering_receipt", "output"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    reproduce(args.original_solution, args.first_receipt, args.second_receipt, args.ordering_receipt, args.output)


if __name__ == "__main__":
    main()

