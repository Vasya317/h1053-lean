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


def linux_comparator_pilot():
    import os

    subprocess.run(["df", "-h", "/", "/mnt"], check=True)
    subprocess.run(["free", "-h"], check=True)
    subprocess.run(["nproc"], check=True)
    subprocess.run(["swapon", "--show"], check=True)
    subprocess.run(["timeout", "20s", "du", "-sh", "/usr/share/dotnet",
                    "/usr/local/lib/android", "/opt/ghc", "/opt/hostedtoolcache"], check=False)
    parts = (
        ("h1053-linux-pilot-v1.part01.bin", 20971520,
         "cc2422c6f2c83c0b5cf88d5f0ee6acdb27e61555e39aece53003acc65cfd6d00"),
        ("h1053-linux-pilot-v1.part02.bin", 19848856,
         "3f608da722caab98738d7eefbfd0f523daf60af80ce864b79fbe05691856a692"),
    )
    present = [(ROOT / filename).is_file() for filename, _, _ in parts]
    if not any(present):
        print("H1053 runner preflight only. No Comparator verdict was produced.", flush=True)
        return
    if not all(present):
        raise ValueError("The exact pilot transfer is incomplete")
    with tempfile.TemporaryDirectory(prefix="h1053-linux-pilot-", dir=os.environ["RUNNER_TEMP"]) as folder:
        scratch = Path(folder)
        archive = scratch / "pilot.tar.gz"
        with archive.open("xb") as target:
            for filename, size, digest in parts:
                source = ROOT / filename
                if source.stat().st_size != size or sha(source) != digest:
                    raise ValueError(f"The pilot transfer bytes differ: {filename}")
                with source.open("rb") as part:
                    shutil.copyfileobj(part, target)
        if sha(archive) != "5c9da8a6d2b125248ccef61b5e37d7a01806e652fd09641ea9ca81b10ef7b8da":
            raise ValueError("The reconstructed pilot differs")
        with tarfile.open(archive, "r:gz") as payload:
            payload.extractall(path=scratch, filter="data")
        archive.unlink()
        checkout = scratch / "checkout"
        output = scratch / "linux-results"
        subprocess.run(["sha256sum", "--check", "--quiet", "SHA256SUMS"], cwd=scratch, check=True)
        command = [sys.executable, "-B", "scripts/replay_comparator_batch.py", str(scratch / "bundles/BUNDLES.json"),
                   str(output), "--roster-sha256",
                   "8e114a34797a58c0cc1d8e5094ae87b7468dcaea72f3d86b221721022aa54093", "--reuse-native-kernels"]
        run = subprocess.run(command, cwd=checkout)
        for file in sorted(output.rglob("*")) if output.exists() else []:
            if file.is_file():
                print(f"H1053_RECEIPT_BEGIN {file.relative_to(output).as_posix()}", flush=True)
                print(file.read_text(encoding="utf-8").rstrip("\n"), flush=True)
                print("H1053_RECEIPT_END", flush=True)
        run.check_returncode()


if __name__ == "__main__":
    import os

    if os.environ.get("GITHUB_REF") == "refs/heads/ci/h1053-linux-comparator":
        linux_comparator_pilot()
        raise SystemExit(0)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path, help="Downloaded h1053-theorem-1-1-exports.tar.gz")
    parser.add_argument("--verify-only", action="store_true", help="Check the export bytes, not the proof")
    args = parser.parse_args()
    replay(args.bundle.resolve(), args.verify_only)
