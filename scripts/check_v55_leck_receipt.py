"""Verify the independently recorded Leck replay and optionally its full group trace."""

import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import re

from check_v55_repaired_exports import load, verify_v55_repaired_exports
from verify import sha
from check_leck_partitioned_trace import verify_summary as verify_partitioned_summary, verify_trace_assets


VERSION = "0.5.0"
COMMIT = "091210930832fdd5ee3df20ffb74b290037abb38"
WINDOWS_BINARY = "6f7afccc7e558a70b6e93ac1c8d21252eb9f80a0deb69ebae5544612ddb66188"
WINDOWS_RELEASE = "223210524440804db3eec4fd2547f1eb959be36f82410e1f35981e30c7fc7bab"
GROUPS = 2787559
START = re.compile(rb"^#(\d+) ")
DONE = re.compile(rb"^checked (\d+) groups in [\d.]+s")


def verify_receipt(path, transfer):
    row = load(path)
    directory = path.parent
    partitioned = row["schema"] == "h1053-v55-leck-partitioned-replay-v1"
    if (row["schema"] not in {"h1053-v55-leck-full-replay-v1", "h1053-v55-leck-partitioned-replay-v1"}
            or row["status"] != "accepted"):
        raise ValueError("The Leck record does not report a full accepted replay")
    if row["exports"] != transfer["exports"]:
        raise ValueError("The Leck record binds a different Challenge/Solution pair")
    order_path = directory / "theorem-1-2-v55-leck-ordering-v1.json"
    order = load(order_path)
    if (row["ordering_sha256"] != sha(order_path) or order["status"] != "record_permutation_verified"
            or order["source_sha256"] != row["exports"]["solution"]["sha256"]
            or order["source_bytes"] != row["exports"]["solution"]["size_bytes"]
            or order["assembly_sha256"] != transfer["assembly_sha256"]
            or row["checker_solution"] != {"sha256": order["output_sha256"], "size_bytes": order["output_bytes"]}
            or order["original_order_source"]["primitive_sequence_sha256"] != order["repaired_source"]["primitive_sequence_sha256"]
            or order["original_order_source"]["unchanged_declaration_sequence_sha256"] != order["repaired_source"]["unchanged_declaration_sequence_sha256"]
            or order["repaired_source"]["declaration_records"] != GROUPS):
        raise ValueError("The Leck input permutation is missing or inconsistent")
    for filename, pin in row["supporting_evidence"].items():
        evidence = (directory / filename).resolve(strict=True)
        if evidence.parent != directory.resolve() or sha(evidence) != pin:
            raise ValueError("A supporting comparison or axiom receipt differs")
    if set(row["supporting_evidence"]) != {
        "theorem-1-2-v55-repaired-definition-closure-v2.json",
        "theorem-1-2-v55-repaired-solution-axioms-v2.json",
        "theorem-1-2-v55-leck-ordering-reproduction-v1.json",
    }:
        raise ValueError("The independent type/definition, axiom and ordering reproduction receipts are required")
    reproduction = load(directory / "theorem-1-2-v55-leck-ordering-reproduction-v1.json")
    reproduction_log = directory / "logs/theorem-1-2-v55-leck-ordering-reproduction-v1.log"
    script = directory.parent.parent / "scripts/order_v55_solution_for_leck.py"
    if (reproduction["status"] != "accepted" or reproduction["exit_code"] != 0
            or reproduction["ordering_sha256"] != row["ordering_sha256"]
            or reproduction["script_sha256"] != sha(script)
            or reproduction["output_sha256"] != order["output_sha256"]
            or reproduction["output_bytes"] != order["output_bytes"]
            or reproduction["declaration_records"] != GROUPS
            or reproduction["log"]["sha256"] != sha(reproduction_log)):
        raise ValueError("The independently repeated ordering command lacks exact evidence")

    if partitioned:
        if row["verification_route"] != "independent_leck_with_exact_pair_comparison":
            raise ValueError("The partitioned replay must identify the independent Leck route")
        verify_partitioned_summary(row, directory)
        return row

    tool = row["tool"]
    if (tool["version"], tool["commit"], tool["windows_binary_sha256"], tool["windows_release_sha256"]) != (
            VERSION, COMMIT, WINDOWS_BINARY, WINDOWS_RELEASE):
        raise ValueError("The recorded native checker differs from the pinned release")
    run = row["run"]
    if (run["exit_code"] != 0 or run["expected_groups"] != GROUPS or run["unique_trace_groups"] != GROUPS
            or run["checker_reported_groups"] != GROUPS or run["duplicate_trace_ids"] or run["out_of_range_trace_ids"]
            or not run["sha256_postcheck"] or run["check_seconds"] <= 0 or not 1 <= run["workers"] <= 256):
        raise ValueError("The exact full Leck trace and terminal verdict are required")
    if run["command"] != ["leck-kernel.exe", "-j", str(run["workers"]), "--stats", "solution.ndjson"]:
        raise ValueError("The recorded checker command differs")
    if run["environment"] != {"LECK_KERNEL_TRACE": "1"}:
        raise ValueError("The complete group trace was not enabled")
    transcripts = {}
    for name in ("positive", "negative", "exact_order_failure", "terminal"):
        item = row["logs"][name]
        log = (directory / item["path"]).resolve(strict=True)
        if log.parent != (directory / "logs").resolve() or sha(log) != item["sha256"]:
            raise ValueError("A recorded Leck control or terminal transcript differs")
        transcripts[name] = log.read_text(encoding="utf-8-sig")
    if row["control_exits"] != {"positive": 0, "negative": 1, "exact_order_failure": 1}:
        raise ValueError("The positive and invalid-proof controls are incomplete")
    if ("checked 1 groups" not in transcripts["positive"]
            or "type mismatch" not in transcripts["negative"]
            or "unavailable constant PublicationFormalization.H1053.f05P9S1Spec" not in transcripts["exact_order_failure"]
            or f"checked {GROUPS} groups" not in transcripts["terminal"]):
        raise ValueError("The kernel logs do not establish the recorded outcomes")
    if not re.fullmatch(r"[a-f0-9]{64}", row["full_trace"]["sha256"]):
        raise ValueError("The full trace digest is missing")
    if row["verification_route"] != "independent_leck_with_exact_pair_comparison":
        raise ValueError("The receipt must identify the distinct independent Leck route")
    return row


def verify_trace(path, receipt):
    raw = gzip.open(path, "rb") if path.suffix == ".gz" else path.open("rb")
    expected = receipt["run"]["expected_groups"]
    seen = bytearray(expected)
    count = 0
    terminals = []
    digest = sha256()
    with raw:
        for line in raw:
            digest.update(line)
            if match := START.match(line):
                index = int(match[1])
                if index >= expected or seen[index]:
                    raise ValueError("Duplicate or out-of-range trace group")
                seen[index] = 1
                count += 1
            elif match := DONE.match(line):
                terminals.append(int(match[1]))
    if (digest.hexdigest() != receipt["full_trace"]["sha256"] or count != expected
            or terminals != [expected]):
        raise ValueError("The complete trace or terminal group count differs")
    print(f"PASS: {count} unique Leck groups and exact full trace SHA-256")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("receipt", type=Path)
    parser.add_argument("repaired_receipt", type=Path)
    parser.add_argument("--trace", type=Path)
    parser.add_argument("--original-trace", type=Path)
    parser.add_argument("--selected-trace", type=Path)
    parser.add_argument("--controls", type=Path)
    args = parser.parse_args()
    partitioned_args = (args.original_trace, args.selected_trace, args.controls)
    if any(partitioned_args) and (not all(partitioned_args) or args.trace):
        parser.error("Provide both partitioned traces and --controls, or a single full trace")
    receipt = verify_receipt(args.receipt, verify_v55_repaired_exports(args.repaired_receipt))
    if all(partitioned_args):
        if receipt["schema"] != "h1053-v55-leck-partitioned-replay-v1":
            parser.error("This receipt describes a single whole-export replay")
        verify_trace_assets(receipt, args.receipt.parent, args.original_trace, args.selected_trace, args.controls)
        print(f"PASS_UNION: {GROUPS}/{GROUPS} groups verified")
    elif args.trace:
        if receipt["schema"] != "h1053-v55-leck-full-replay-v1":
            parser.error("This receipt requires both partitioned traces")
        verify_trace(args.trace, receipt)
    else:
        print("PASS_RECEIPT_ONLY: Raw trace coverage was not evaluated.")

if __name__ == "__main__":
    main()

