"""Audit proof-group coverage without changing any export records."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import re

START=re.compile(rb"^#(\d+) ")
DONE=re.compile(rb"^\+(\d+) ")
END=re.compile(rb"^checked (\d+) selected groups of (\d+) in ([\d.]+)s")
EXPECTED=2787559
CHUNK=3111
ORDERED="461a00c445d50684a9a8ba7e2a0057bb8e9497468a39ba84c56b5c87c1452287"
STOCK_BINARY="6f7afccc7e558a70b6e93ac1c8d21252eb9f80a0deb69ebae5544612ddb66188"
SELECTED_BINARY="b160182a772506613714f26837d508df89102d1ee93ba6efe78d2f9477729626"


def sha(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f,"sha256").hexdigest()


def verify_prefix(roster, prefix, selected_file):
    row=json.loads(roster.read_bytes())
    if (row["expected_groups"],row["old_chunk_size"],row["old_workers"],row["ordered_solution_sha256"],
            row["original_stock_binary_sha256"])!=(EXPECTED,CHUNK,28,ORDERED,STOCK_BINARY):
        raise ValueError("Original trace identity or stock group scheduling differs")
    digest=hashlib.sha256()
    size=0
    last={}
    starts=0
    stream=gzip.open(prefix,"rb") if prefix.suffix==".gz" else prefix.open("rb")
    with stream:
        for line in stream:
            digest.update(line)
            size+=len(line)
            if match:=START.match(line):
                index=int(match[1])
                chunk=index//CHUNK
                if index>=EXPECTED or index!=last.get(chunk,chunk*CHUNK-1)+1:
                    raise ValueError(f"Original group trace not contiguous in chunk: {index}")
                last[chunk]=index
                starts+=1
    if (digest.hexdigest()!=row["trace_prefix_sha256"] or starts!=row["trace_unique_starts"]
            or size!=row["trace_prefix_bytes"]):
        raise ValueError("Original trace hash or count differs")
    accepted=bytearray(EXPECTED)
    for chunk,index in last.items():
        first=chunk*CHUNK
        accepted[first:index]=b"\x01"*(index-first)
    ids=list(map(int,selected_file.read_text(encoding="ascii").splitlines()))
    selected=set(ids)
    if (sum(accepted)!=row["proven_groups"] or hashlib.sha256(accepted).hexdigest()!=row["original_completed_bitmap_sha256"]
            or sha(selected_file)!=row["selected_groups_sha256"] ):
        raise ValueError("Original completed bitmap or selected IDs differ")
    if len(ids)!=len(selected) or len(ids)!=row["selected_groups"]:
        raise ValueError("Duplicate or wrong number of selected IDs")
    if selected!={i for i in range(EXPECTED) if not accepted[i]}:
        raise ValueError("Selected IDs are not the exact complement of accepted groups")
    print(f"PASS: {sum(accepted)} prior successful groups + {len(selected)} selected groups = {EXPECTED}")
    return row,selected


def verify_remainder(receipt, path, selected):
    run=json.loads(receipt.read_bytes())
    if (run["status"]!="accepted" or run["exit_code"]!=0 or run["binary_sha256"]!=SELECTED_BINARY
            or not run["sha256_postcheck"] or run["trace_errors"] or run["selected"]!=len(selected)
            or run["started"]!=len(selected) or run["completed"]!=len(selected)):
        raise ValueError("Selected terminal acceptance, binary or exact count differs")
    if ORDERED not in {x["sha256"] for x in run["input_hashes"].values()}:
        raise ValueError("Selected checker did not bind the exact ordered export")
    starts=set()
    accepted=set()
    markers=[]
    digest=hashlib.sha256()
    stream=gzip.open(path,"rb") if path.suffix==".gz" else path.open("rb")
    with stream:
        for line in stream:
            digest.update(line)
            if match:=START.match(line):
                i=int(match[1])
                if i not in selected or i in starts:
                    raise ValueError(f"Unexpected selected group start: {i}")
                starts.add(i)
            elif match:=DONE.match(line):
                i=int(match[1])
                if i not in selected or i not in starts or i in accepted:
                    raise ValueError(f"Unexpected selected group completion: {i}")
                accepted.add(i)
            elif match:=END.match(line):
                markers.append((int(match[1]),int(match[2])))
    if (digest.hexdigest()!=run["log_sha256"] or starts!=accepted or accepted!=selected
            or markers!=[(len(selected),EXPECTED)]):
        raise ValueError("Selected checker trace lacks exact full complement acceptance")
    print(f"PASS: {len(accepted)} selected kernel acceptances, exact full union {EXPECTED}/{EXPECTED}")


def verify_summary(row, directory):
    """Check all small, versioned evidence before exposing an accepted route."""
    expected_names = {
        "selection_receipt", "selection_ids", "selected_run", "selected_build",
        "source_audit", "original_scheduler", "controls", "terminal_log",
    }
    files = row["partitioned_evidence"]
    if set(files) != expected_names:
        raise ValueError("The partitioned evidence index is incomplete")
    paths = {}
    base = directory.resolve()
    for key, entry in files.items():
        path = (base / entry["path"]).resolve(strict=True)
        if base not in path.parents or not path.is_file() or sha(path) != entry["sha256"]:
            raise ValueError(f"Partitioned evidence file differs: {key}")
        paths[key] = path

    load = lambda key: json.loads(paths[key].read_bytes())
    selection = load("selection_receipt")
    run = load("selected_run")
    build = load("selected_build")
    audit = load("source_audit")
    original = load("original_scheduler")
    controls = load("controls")
    ids = list(map(int, paths["selection_ids"].read_text(encoding="ascii").splitlines()))
    if (selection["expected_groups"], selection["old_chunk_size"], selection["old_workers"],
            selection["ordered_solution_sha256"], selection["original_stock_binary_sha256"]) != (
                EXPECTED, CHUNK, 28, ORDERED, STOCK_BINARY):
        raise ValueError("Original checked ranges do not bind the exact stock replay")
    if (len(ids) != len(set(ids)) or len(ids) != selection["selected_groups"]
            or any(i < 0 or i >= EXPECTED for i in ids)
            or sha(paths["selection_ids"]) != selection["selected_groups_sha256"]
            or selection["proven_groups"] + len(ids) != EXPECTED):
        raise ValueError("Partition roster does not account for the entire exact export")
    if row["coverage"] != {"groups": EXPECTED, "original_completed": selection["proven_groups"],
                           "selected_completed": len(ids)}:
        raise ValueError("Partitioned coverage summary differs from its roster")
    if (run["status"] != "accepted" or run["exit_code"] != 0 or not run["sha256_postcheck"]
            or run["binary_sha256"] != SELECTED_BINARY or run["trace_errors"]
            or (run["selected"], run["started"], run["completed"]) != (len(ids),)*3
            or (run["terminal"]["selected"], run["terminal"]["total"]) != (len(ids), EXPECTED)
            or run["selection_receipt_sha256"] != sha(paths["selection_receipt"])):
        raise ValueError("Selected run has no exact accepted terminal verdict")
    expected_inputs = {
        "challenge": row["exports"]["challenge"],
        "original_repaired_solution": row["exports"]["solution"],
        "checker_solution": row["checker_solution"],
        "selection": {"size_bytes": paths["selection_ids"].stat().st_size,
                      "sha256": sha(paths["selection_ids"])},
    }
    if run["input_hashes"] != expected_inputs:
        raise ValueError("Selected run binds different proof or roster bytes")
    patch = directory.parent.parent / "scripts/leck-selected-scheduler-v1.patch"
    if (build["binary_sha256"] != SELECTED_BINARY or build["upstream_version"] != "0.5.6"
            or build["upstream_commit"] != "767e8cbfafc428c4c8f92965db670c3caa909aa7"
            or build["upstream_release_sha256"] != "af37fbbf9185de633209c4b5e3d7c3edece8b786863957242dceb5ff35217e11"
            or build["scheduler_patch_sha256"] != sha(patch)
            or run["source_selection_patch_sha256"] != sha(patch)
            or build["source_audit_sha256"] != sha(paths["source_audit"])
            or build["control_receipt_sha256"] != sha(paths["controls"])
            or build["source_archive_sha256"] != audit["source_archive_sha256"]
            or audit["selection_patch_sha256"] != sha(patch)
            or set(audit["modified_files"]) != {"kernel/src/check.rs", "kernel/src/main.rs"}
            or audit["verified_unmodified_source_members"] != 8724):
        raise ValueError("Selected checker provenance or scheduler-only source patch differs")
    if original["binary_sha256"] != STOCK_BINARY:
        raise ValueError("Original trace scheduling source does not identify the stock binary")
    if (controls["status"] != "accepted" or controls["binary_sha256"] != SELECTED_BINARY
            or controls["source_patch_sha256"] != sha(patch)
            or controls["known_full_reference_groups"] != 22889
            or {k: v["exit"] for k, v in controls["outcomes"].items()}
                != {"positive": 0, "negative": 1, "duplicate": 2, "outside": 2, "even": 0, "odd": 0}
            or sum(controls["outcomes"][k]["selected_groups"] for k in ("even", "odd")) != 22889):
        raise ValueError("The selected checker controls and disjoint full reference check are incomplete")
    if f"checked {len(ids)} selected groups of {EXPECTED}" not in paths["terminal_log"].read_text(encoding="utf-8"):
        raise ValueError("Selected terminal excerpt lacks the exact count")
    if (row["original_trace"]["sha256"] != selection["trace_prefix_sha256"]
            or row["selected_trace"]["sha256"] != run["log_sha256"]):
        raise ValueError("The raw proof traces differ from the accepted evidence")
    for key in ("original_trace", "selected_trace", "control_archive"):
        asset = row[key]
        if not re.fullmatch(r"[a-f0-9]{64}", asset["compressed_sha256"]) or asset["compressed_bytes"] <= 0:
            raise ValueError(f"Invalid digest or size for the proof-data asset: {key}")
    return paths


def verify_trace_assets(row, directory, original_trace, selected_trace):
    paths = verify_summary(row, directory)
    for path, key in ((original_trace, "original_trace"), (selected_trace, "selected_trace")):
        asset = row[key]
        if path.suffix == ".gz" and (path.stat().st_size != asset["compressed_bytes"]
                                      or sha(path) != asset["compressed_sha256"]):
            raise ValueError(f"Compressed proof-data asset differs: {key}")
    _, selected = verify_prefix(paths["selection_receipt"], original_trace, paths["selection_ids"])
    verify_remainder(paths["selected_run"], selected_trace, selected)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("roster",type=Path);p.add_argument("prefix",type=Path);p.add_argument("ids",type=Path)
    p.add_argument("--receipt",type=Path);p.add_argument("--trace",type=Path)
    args=p.parse_args()
    _,selected=verify_prefix(args.roster,args.prefix,args.ids)
    if bool(args.receipt)!=bool(args.trace):p.error("--receipt and --trace must be supplied together")
    if args.receipt:verify_remainder(args.receipt,args.trace,selected)
