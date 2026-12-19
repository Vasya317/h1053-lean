"""Replay and bind the published finite witnesses for H1053 Theorem 1.2."""

import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
from hashlib import file_digest, sha256
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import zipfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from restore import unpack

PINNED = {
    "B9_CERTIFICATES.zip": "8564387c362fc8cfd70228c9fed6a14b09956f697fb481521b5cde43e15b4f69",
    "H1053-Lean-source.zip": "44a081ab521c28de7fcd1dbcf77f4f3113d5d6ec923f2c3de1de546d4f803b1d",
    "endpoint-witness-map.json": "ab04cb680462bd52baa3a898555207c63011980cb60892c10de09b4e770d5565",
    "rank-protocol-index.json": "828968894daf186276301dc2c20b1c7597fd19fabfab480d03ef99ff0bba6dd1",
    "mathematical-scope.json": "0f790259df3aaf2bca041500786039afdb8b69f515aaf1449d9043452b0a9b80",
}
COORDINATES = ("B0", "p", "s", "u")
WITNESS_PATH = re.compile(r"rank_certificates/(b7|b8|b9u5|b9u6)_(\d{3})\.json")
KNOWN_STATUS_DRIFT = ("F03-TRANSPORT-DEFINITIONS", "STATIC_INPUT_INVENTORY_V5.json")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    with path.open("rb") as stream:
        return file_digest(stream, "sha256").hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def counts(values):
    return Counter({degree: count for degree, count in enumerate(values) if count})


def bind_endpoints(endpoints, records):
    unique = set()
    obligations = set()
    edges = 0
    uses = set()
    for endpoint in endpoints:
        coordinates = tuple(endpoint[key] for key in COORDINATES)
        key = (*coordinates, tuple(endpoint["m"]))
        rank_type = endpoint["rank_type"]
        obligation = (*key, rank_type)
        require(rank_type in {"cover", "injection"}, f"Unsupported rank direction: {obligation}")
        require(obligation not in obligations, f"Repeated endpoint obligation: {obligation}")
        obligations.add(obligation)
        unique.add(key)
        require(endpoint["edges"], f"Missing witness for {obligation}")
        for path, pairs in endpoint["edges"]:
            require(path in records, f"Missing witness {path} for {obligation}")
            witness = records[path]
            require(tuple(witness[k] for k in COORDINATES) == coordinates, f"Wrong witness coordinates: {path}")
            require(all(a >= b for a, b in pairs), f"Invalid direction in degree assignment: {path}")
            larger = Counter(a for a, _ in pairs)
            smaller = Counter(b for _, b in pairs)
            endpoint_counts = counts(endpoint["m"])
            witness_counts = counts(witness["m"])
            if rank_type == "cover":
                valid = larger <= endpoint_counts and smaller == witness_counts and witness["rank"] == witness["H"]
            else:
                valid = larger <= witness_counts and smaller == endpoint_counts and witness["rank"] == witness["D"]
            require(valid, f"Degree assignment or full-rank direction mismatch for {obligation}: {path}")
            uses.add(path)
            edges += 1
    require(len(obligations) == 402 and len(unique) == 387, "Unexpected published endpoint counts")
    require(uses == records.keys() and edges == 403, "Incomplete witness use or edge coverage")
    return {"cover": sum(key[-1] == "cover" for key in obligations),
            "injection": sum(key[-1] == "injection" for key in obligations),
            "obligations": len(obligations), "unique_lists": len(unique), "edges": edges}


def bind_transcripts(records, scope, certificate_dir, source_archive):
    checked_sources = {}
    tasks = []
    with zipfile.ZipFile(source_archive) as source:
        for path, entry in sorted(records.items()):
            match = WITNESS_PATH.fullmatch(path)
            require(match is not None, f"Unexpected witness path: {path}")
            group, index = match.groups()
            identifier = f"{group}:{index}"
            transcript_path = certificate_dir / path
            transcript_sha = digest(transcript_path)
            transcript = read(transcript_path)
            binding = scope.pop(identifier, None)
            require(binding is not None, f"Missing Lean source binding: {identifier}")
            require(transcript_sha == entry["sha256"].lower() == binding["transcript_sha256"].lower(),
                    f"Transcript hash differs for {identifier}")
            require(transcript["matrix_sha256"] == entry["matrix_sha256"].lower()
                    == binding["matrix_sha256"].lower(), f"Matrix digest differs for {identifier}")
            require(all(transcript[key] == entry[key] for key in ("H", "D", "p", "s", "u", "rank", "seed"))
                    and transcript["counts"] == entry["m"], f"Transcript metadata differs for {identifier}")
            source_path = binding["source"]
            if source_path not in checked_sources:
                checked_sources[source_path] = sha256(source.read(source_path)).hexdigest()
            require(binding["declarations"] and checked_sources[source_path] == binding["source_sha256"].lower(),
                    f"Archived Lean source hash differs for {identifier}")
            tasks.append((str(certificate_dir), group, int(index)))
    require(not scope and len(tasks) == 274, "The transcript and Lean binding sets differ")
    return tasks, len(checked_sources)


def audit_historical_status(folder):
    status = read(folder / "STATUS_F01_F06.json")
    provenance = read(folder / "PUBLIC_COPY_PROVENANCE.json")["changed_members"]
    results = []
    for finding in status["findings"]:
        for item in finding["files"]:
            path = item["path"]
            actual = digest(folder / path)
            recorded = item["sha256"].lower()
            if actual != recorded:
                derivative = provenance.get(path, {})
                require((finding["id"], path) == KNOWN_STATUS_DRIFT
                        and derivative.get("original_sha256", "").lower() == recorded
                        and derivative.get("derivative_sha256", "").lower() == actual,
                        f"Unexpected historical status mismatch: {path}")
                results.append({"finding": finding["id"], "member": path,
                                "historical_sha256": recorded, "public_derivative_sha256": actual})
    require(len(results) == 1, "The pinned archive's historical status record changed unexpectedly")
    return results


def replay_one(task):
    directory, group, index = task
    result = subprocess.run([sys.executable, "-B", "verify_f06_transcript.py", group, str(index)],
                            cwd=directory, check=True, capture_output=True, text=True, encoding="utf-8")
    line = result.stdout.strip()
    require(line.startswith(f"PASS independent reduction {group} {index} rank "),
            f"Missing independent-reduction result: {group}:{index}")
    return line


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("published", type=Path, help="The published directory restored from Zenodo")
    parser.add_argument("--workers", type=int, default=1, choices=range(1, 5))
    parser.add_argument("--bindings-only", action="store_true", help="Check scope and hashes without replaying ranks")
    args = parser.parse_args()
    require(not sys.flags.optimize, "The archived replay uses assertions and requires normal Python mode")
    work = args.published.resolve(strict=True)
    for name, pinned in PINNED.items():
        require(digest(work / name) == pinned, f"Published file hash mismatch: {name}")
    witness_index = read(work / "rank-protocol-index.json")
    endpoint_index = read(work / "endpoint-witness-map.json")
    for index in (witness_index, endpoint_index):
        require(index["archive_sha256"].lower() == PINNED["B9_CERTIFICATES.zip"]
                and index["rank_witnesses"] == 274 and index["endpoint_obligations"] == 402
                and index["unique_degree_lists"] == 387, "Published index metadata differs")
    ranks = witness_index["rows"]
    records = {row["path"]: row for row in ranks}
    require(len(ranks) == len(records) == 274, "Witness index keys are not unique")
    endpoints = bind_endpoints(endpoint_index["rows"], records)
    with tempfile.TemporaryDirectory(prefix="h1053-finite-") as directory:
        folder = Path(directory) / "certificates"
        unpack(work / "B9_CERTIFICATES.zip", folder)
        subprocess.run([sys.executable, "-B", "verify_manifest.py"], cwd=folder, check=True)
        mismatches = audit_historical_status(folder)
        scope = read(work / "mathematical-scope.json")["rank_requests"]
        tasks, source_count = bind_transcripts(records, scope, folder, work / "H1053-Lean-source.zip")
        print(f"Verified archived bindings for {len(tasks)} transcripts and {source_count} Lean sources.", flush=True)
        print(f"Verified {endpoints['obligations']} obligations, {endpoints['unique_lists']} lists and "
              f"{endpoints['edges']} degree assignments.", flush=True)
        replayed = []
        if not args.bindings_only:
            with ProcessPoolExecutor(max_workers=args.workers) as pool:
                for future in as_completed([pool.submit(replay_one, task) for task in tasks]):
                    line = future.result()
                    replayed.append(line)
                    print(f"[{len(replayed):03d}/{len(tasks)}] {line}", flush=True)
            require(len(replayed) == len(set(replayed)) == len(tasks), "Incomplete independent reductions")
    print(json.dumps({"archived_status_binding": "historical_hash_differs_from_public_derivative",
                      "historical_status_mismatches": mismatches, "archive_sha256": PINNED,
                      "lean_sources": source_count, "transcripts_bound": len(tasks),
                      "transcripts_replayed": len(replayed), "endpoints": endpoints}, indent=2))


if __name__ == "__main__":
    main()
