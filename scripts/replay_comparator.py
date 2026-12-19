"""Verify recorded proof export bytes, then run the Linux Comparator replay."""

import argparse
from contextlib import nullcontext
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile

from check_native_exports import verify_exports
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
    wanted = {f"{kind}.ndjson": spec for kind, spec in expected.items()}
    with tarfile.open(bundle, "r|gz") as archive:
        for member in archive:
            spec = wanted.pop(member.name, None)
            if spec is None:
                raise ValueError("Unexpected proof export member set")
            if not member.isfile() or member.size != spec["size_bytes"]:
                raise ValueError(f"Unexpected proof export type or size: {member.name}")
            digest = sha256()
            with archive.extractfile(member) as inp, (
                nullcontext() if directory is None else (directory / member.name).open("xb")
            ) as out:
                for block in iter(lambda: inp.read(1024 * 1024), b""):
                    digest.update(block)
                    if out is not None:
                        out.write(block)
            if digest.hexdigest() != spec["sha256"]:
                raise ValueError(f"Proof export SHA-256 mismatch: {member.name}")
            print(f"PASS: {member.name} SHA-256, {member.size} bytes", flush=True)
    if wanted:
        raise ValueError("Unexpected proof export member set")


def require_sandbox(verify_only):
    if not verify_only and (sys.platform != "linux" or not shutil.which("bwrap")):
        raise ValueError("Sandboxed replay needs Linux and bubblewrap; use --verify-only for hashes")


def run_comparator(directory, config, *, paranoid=True, expected_commit=None, strict_definitions=False):
    sandbox = shutil.which("bwrap")
    if not sandbox:
        raise ValueError("Sandboxed replay needs bubblewrap on PATH")
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip()).resolve(strict=True)
    lean = prefix / "bin/lean"
    lake = prefix / "bin/lake"
    if expected_commit is not None:
        actual = commit_from_version(subprocess.check_output([lean, "--version"], cwd=ROOT, text=True))
        if expected_commit != actual:
            raise ValueError("The installed Lean executable differs from the recorded commit")
    challenge = str(directory / "challenge.ndjson")
    solution = str(directory / "solution.ndjson")
    command = [lake, "comparator", "--config", config,
               "--challenge-from-export", challenge, "--solution-from-export", solution]
    if paranoid:
        command.append("--paranoid")
    env = dict(os.environ, COMPARATOR_BWRAP=str(Path(sandbox).resolve(strict=True)))
    subprocess.run(command, cwd=ROOT, env=env, check=True)
    print("PASS: sandboxed Comparator", flush=True)
    dynlib = prefix / "lib/lean/libLake_shared.so"
    checker = ("scripts/compare-export-definition-closure.lean" if strict_definitions
               else "scripts/compare-proof-exports.lean")
    subprocess.run([lean, "-j", "1", "--trust=0", "-DwarningAsError=true",
                    "--load-dynlib", dynlib, "--run", checker, challenge, solution, config],
                   cwd=ROOT, check=True)


def commit_from_version(version):
    match = re.search(r"\bcommit ([0-9a-f]{40})\b", version)
    if not match:
        raise ValueError("The Lean version does not identify a full commit")
    return match[1]


def replay(bundle, verify_only):
    require_sandbox(verify_only)
    hosted, exports = load_receipts()
    if sha(bundle) != hosted["export_bundle_sha256"]:
        raise ValueError("Proof export bundle SHA-256 mismatch")
    replay_archive(bundle, exports, "comparator.json", verify_only)


def replay_archive(bundle, exports, config, verify_only, **options):
    if verify_only:
        unpack_exports(bundle, None, exports)
        return
    with tempfile.TemporaryDirectory(prefix="h1053-replay-") as temporary:
        directory = Path(temporary)
        unpack_exports(bundle, directory, exports)
        run_comparator(directory, config, **options)


def replay_recorded(exports, receipt_path, verify_only, *, paranoid=True):
    require_sandbox(verify_only)
    receipt = json.loads(receipt_path.read_bytes())
    if receipt["schema"] != "h1053-native-proof-replay-v1":
        raise ValueError("Unsupported native replay receipt")
    if receipt["toolchain"] != (ROOT / "lean-toolchain").read_text().strip():
        raise ValueError("Proof exports belong to a different toolchain")
    config = receipt["config"]
    pins = receipt["inputs_sha256"]
    if config not in pins or "scripts/compare-proof-exports.lean" not in pins:
        raise ValueError("Export receipt must pin the Comparator configuration and statement check")
    for name, digest in pins.items():
        path = (ROOT / name).resolve(strict=True)
        if not path.is_relative_to(ROOT.resolve()) or sha(path) != digest:
            raise ValueError(f"Repository input differs: {name}")
    targets = json.loads((ROOT / config).read_bytes())["theorem_names"]
    if targets != receipt["wrapper_declarations"]:
        raise ValueError("Comparator target declarations differ from the export receipt")

    options = {} if verify_only else {
        "paranoid": paranoid,
        "strict_definitions": True,
        "expected_commit": commit_from_version(receipt["lean_version"]),
    }
    if exports.is_dir():
        verify_exports(receipt, exports)
        if not verify_only:
            run_comparator(exports, config, **options)
    else:
        replay_archive(exports, receipt["exports"], config, verify_only, **options)


def replay_v55_transfer(bundle, receipt_path, verify_only, *, paranoid=True):
    require_sandbox(verify_only)
    receipt = json.loads(receipt_path.read_bytes())
    attempt_path = ROOT / "docs/verification/theorem-1-2-export-attempt-v1.json"
    attempt = json.loads(attempt_path.read_bytes())
    if (receipt["schema"] != "h1053-v55-proof-transfer-v1"
            or receipt["original_attempt_sha256"] != sha(attempt_path)
            or receipt["sandboxed_comparator"] != "not_run"):
        raise ValueError("The V55 transfer must bind the original Challenge receipt")
    config = "comparator/archived/mixed-b9.json"
    for name, digest in attempt["inputs_sha256"].items():
        if sha(ROOT / name) != digest:
            raise ValueError(f"The V55 source pin differs: {name}")
    wrapper = json.loads((ROOT / config).read_bytes())["theorem_names"]
    exports = receipt["exports"]
    challenge = attempt["export"]["challenge"]
    if (wrapper != [attempt["comparison_target"]] or set(exports) != {"challenge", "solution"}
            or any(exports["challenge"][key] != challenge[key] for key in ("size_bytes", "sha256"))
            or any(type(row["size_bytes"]) is not int or row["size_bytes"] <= 0
                   or re.fullmatch(r"[a-f0-9]{64}", row["sha256"]) is None for row in exports.values())):
        raise ValueError("The V55 export pair differs from the original Challenge or wrapper")
    packaged = receipt["archive"]
    if bundle.stat().st_size != packaged["bytes"] or sha(bundle) != packaged["sha256"]:
        raise ValueError("The reconstructed V55 archive SHA-256 or size differs")
    replay_archive(bundle, exports, config, verify_only, paranoid=paranoid, strict_definitions=True,
                   expected_commit=attempt["lean_commit"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("exports", type=Path, help="A proof export tar.gz bundle or a recorded export directory")
    receipts = parser.add_mutually_exclusive_group()
    receipts.add_argument("--native-receipt", type=Path, help="Verify a recorded native export pair before replay")
    receipts.add_argument("--v55-transfer", type=Path, help="Verify the assembled Theorem 1.2 proof archive before replay")
    parser.add_argument("--verify-only", action="store_true", help="Check the export bytes, not the proof")
    parser.add_argument("--kernel-mode", choices=("paranoid", "lean"), default="paranoid",
                        help="Select the kernel checks inside the sandboxed native-export replay")
    args = parser.parse_args()
    if args.v55_transfer is not None:
        replay_v55_transfer(args.exports.resolve(strict=True), args.v55_transfer.resolve(strict=True), args.verify_only,
                            paranoid=args.kernel_mode == "paranoid")
    elif args.native_receipt is None:
        if args.kernel_mode != "paranoid":
            parser.error("Theorem 1.1 uses the kernel mode recorded in its hosted receipt")
        replay(args.exports.resolve(strict=True), args.verify_only)
    else:
        replay_recorded(args.exports.resolve(strict=True), args.native_receipt.resolve(strict=True), args.verify_only,
                        paranoid=args.kernel_mode == "paranoid")
