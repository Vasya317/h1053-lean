"""Verify the public proof export bundle, then run the Linux Comparator replay."""

import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

from verify import ROOT, sha


def load_receipts():
    docs = ROOT / "docs" / "verification"
    hosted = json.loads((docs / "theorem-1-1-hosted-comparator-v1.json").read_bytes())
    source = json.loads((docs / "theorem-1-1-statement-match-v1.json").read_bytes())
    if hosted["toolchain"] != (ROOT / "lean-toolchain").read_text().strip():
        raise ValueError("Proof exports belong to a different toolchain")
    for name in ("comparator.json", "Challenge.lean", "Solution.lean"):
        if sha(ROOT / name) != source["source_sha256"][name]:
            raise ValueError(f"Proof exports do not match {name}")
    exports = source["exports"]
    for kind in ("challenge", "solution"):
        if exports[kind]["sha256"] != hosted[f"{kind}_sha256"]:
            raise ValueError(f"Mismatched {kind} receipts")
    return hosted, exports


def unpack_exports(bundle, directory, expected):
    with tarfile.open(bundle, "r:gz") as archive:
        members = archive.getmembers()
        wanted = {f"{kind}.ndjson": spec for kind, spec in expected.items()}
        if len(members) != len(wanted) or {member.name for member in members} != set(wanted):
            raise ValueError("Unexpected proof export member set")
        for member in members:
            spec = wanted[member.name]
            if not member.isfile() or member.size != spec["size_bytes"]:
                raise ValueError(f"Unexpected proof export type or size: {member.name}")
            path = directory / member.name
            with archive.extractfile(member) as inp, path.open("xb") as out:
                shutil.copyfileobj(inp, out, length=1024 * 1024)
            if sha(path) != spec["sha256"]:
                raise ValueError(f"Proof export SHA-256 mismatch: {member.name}")
            print(f"PASS: {member.name} SHA-256, {member.size} bytes", flush=True)


def replay(bundle, verify_only):
    if not verify_only and (sys.platform != "linux" or not shutil.which("bwrap")):
        raise ValueError("Sandboxed replay needs Linux and bubblewrap; use --verify-only for hashes")
    hosted, exports = load_receipts()
    if sha(bundle) != hosted["export_bundle_sha256"]:
        raise ValueError("Proof export bundle SHA-256 mismatch")
    with tempfile.TemporaryDirectory(prefix="h1053-replay-") as temporary:
        directory = Path(temporary)
        unpack_exports(bundle, directory, exports)
        if verify_only:
            return
        challenge = str(directory / "challenge.ndjson")
        solution = str(directory / "solution.ndjson")
        subprocess.run(["lake", "comparator", "--config", "comparator.json", "--paranoid",
                        "--challenge-from-export", challenge, "--solution-from-export", solution],
                       cwd=ROOT, check=True)
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()
        dynlib = str(Path(prefix) / "lib/lean/libLake_shared.so")
        subprocess.run(["lean", "--load-dynlib", dynlib, "--run", "scripts/compare-proof-exports.lean",
                        challenge, solution], cwd=ROOT, check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="Downloaded h1053-theorem-1-1-exports.tar.gz")
    parser.add_argument("--verify-only", action="store_true", help="Check the export bytes, not the proof")
    args = parser.parse_args()
    replay(args.bundle.resolve(), args.verify_only)
