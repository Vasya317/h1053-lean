"""Replay pinned H1053 Comparator transfer bundles one at a time."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_v55_native_receipt import KERNELS
from replay_comparator import require_sandbox
from verify import ROOT, sha


ARCHIVE_NAME = re.compile(r"h1053-[a-z0-9-]+-proof-exports\.tar\.gz\Z")
HEX = re.compile(r"[a-f0-9]{64}\Z")
REPLAY = "scripts/replay_comparator.py"
V55_CONFIG = "comparator/archived/mixed-b9.json"
RUNTIME_INPUTS = (REPLAY, "scripts/check_native_exports.py", "scripts/compare-export-definition-closure.lean",
                  "scripts/replay_comparator_batch.py", "lean-toolchain", "lakefile.toml", "lake-manifest.json")


def kernel_mode(config):
    return "lean" if config in {"comparator/archived/two-late-v2.json", "comparator/archived/two-late-mixed.json"} else "paranoid"


def proof_member_pins(exports):
    return {name: {field: proof[field] for field in ("size_bytes", "sha256")} for name, proof in exports.items()}


def has_exact_native_kernels(targets, exports):
    pair = proof_member_pins(exports)
    if set(pair) != {"challenge", "solution"}:
        return False
    expected = dict.fromkeys(KERNELS, 0)
    return bool(targets) and all(row.get("proof_exports") == pair
                                 and row["kernel_replay"].get("kernels") == expected for row in targets)


def replay_arguments(bundle, receipt_option, receipt, mode, verify_only):
    args = [bundle, receipt_option, receipt, "--kernel-mode", mode]
    return args + (["--verify-only"] if verify_only else [])


def pinned_file(path, directory, digest, size=None):
    actual = path.resolve(strict=True)
    if (not actual.is_relative_to(directory) or actual != path or not actual.is_file()
            or not isinstance(digest, str) or not HEX.fullmatch(digest)
            or (size is not None and (type(size) is not int or actual.stat().st_size != size))
            or sha(actual) != digest):
        raise ValueError(f"Pinned file differs or leaves its directory: {path.name}")
    return actual


def roster_jobs(roster, digest):
    pinned_file(roster, roster.parent, digest)
    data = json.loads(roster.read_bytes())
    if (data["kind"] != "exact proof export transfer bundles" or data["linux_comparator_verdict"] != "pending"
            or not data["bundles"] or data["bundle_count"] != len(data["bundles"])):
        raise ValueError("Invalid Comparator bundle roster")
    jobs = []
    for row in data["bundles"]:
        name, receipt = row["file"], row["receipt"]
        mode = row["command"][-1]
        if (not ARCHIVE_NAME.fullmatch(name) or mode not in {"lean", "paranoid"}
                or row["command"] != ["python3", "-B", REPLAY, name, "--native-receipt", receipt, "--kernel-mode", mode]):
            raise ValueError(f"The recorded command does not describe the pinned native bundle: {name}")
        receipt_path = pinned_file(ROOT / receipt, ROOT, row["receipt_sha256"])
        bundle = pinned_file(roster.parent / name, roster.parent, row["sha256"], row["bytes"])
        native = json.loads(receipt_path.read_bytes())
        jobs.append({"bundle": bundle, "receipt": receipt_path, "receipt_option": "--native-receipt",
                     "config": native["config"], "mode": mode, "wrappers": native["wrapper_declarations"],
                     "published": native["published_declarations"], "exports": native["exports"],
                     "archive_sha256": row["sha256"], "receipt_sha256": row["receipt_sha256"]})
    return jobs


def v55_job(transfer, digest):
    pinned_file(transfer, transfer.parent, digest)
    data = json.loads(transfer.read_bytes())
    if data["schema"] != "h1053-v55-proof-transfer-v1" or not ARCHIVE_NAME.fullmatch(data["archive"]["file"]):
        raise ValueError("Invalid V55 transfer receipt")
    archive = data["archive"]
    bundle = pinned_file(transfer.parent / archive["file"], transfer.parent, archive["sha256"], archive["bytes"])
    attempt = json.loads((ROOT / "docs/verification/theorem-1-2-export-attempt-v1.json").read_bytes())
    return {"bundle": bundle, "receipt": transfer, "receipt_option": "--v55-transfer", "config": V55_CONFIG,
            "mode": "paranoid", "wrappers": [attempt["comparison_target"]], "exports": data["exports"],
            "published": [attempt["archived_declaration"]], "archive_sha256": archive["sha256"], "receipt_sha256": digest}


def verify_roster(jobs, reuse_native_kernels=False):
    declarations = json.loads((ROOT / "docs/verification/result-evidence-v1.json").read_bytes())["declarations"]
    completed = set()
    for job in jobs:
        config = job["config"]
        if config in completed:
            raise ValueError(f"Duplicate comparison configuration: {config}")
        completed.add(config)
        expected = {name: row["comparison_targets"]["theorem"] for name, row in declarations.items()
                    if row.get("comparison_targets", {}).get("config") == config}
        if (len(expected) != len(job["published"]) or expected.keys() != set(job["published"])
                or set(expected.values()) != set(job["wrappers"]) or len(expected) != len(job["wrappers"])):
            raise ValueError(f"The transfer does not cover the recorded declaration set: {config}")
        if job["mode"] != kernel_mode(config) or set(job["exports"]) != {"challenge", "solution"}:
            raise ValueError(f"The staged Comparator mode or proof-member set differs: {config}")
        if reuse_native_kernels and has_exact_native_kernels(
            [declarations[name] for name in expected], job["exports"]
        ):
            job["mode"] = "lean"


def terminal_status(job, log, exit_code, verify_only):
    lines = set(log.read_text(encoding="utf-8", errors="replace").splitlines())
    members = {f"PASS: {kind}.ndjson SHA-256, {proof['size_bytes']} bytes" for kind, proof in job["exports"].items()}
    if exit_code or not members <= lines:
        return "unaccepted"
    if verify_only:
        return "bytes_verified"
    cfg = json.loads((ROOT / job["config"]).read_bytes())
    strict = f"PASS: {len(cfg['theorem_names'])} theorem types and {len(cfg['definition_names'])} definition dependency closures"
    return "sandboxed_comparator_accepted" if {"PASS: sandboxed Comparator", strict} <= lines else "unaccepted"


def write_exact(path, body):
    data = (json.dumps(body, indent=2) + "\n").encode("utf-8")
    if not path.exists():
        with TemporaryDirectory(prefix=".pending-", dir=path.parent) as stage:
            pending = Path(stage) / path.name
            pending.write_bytes(data)
            try:
                if os.name == "nt":
                    pending.rename(path)
                else:
                    os.link(pending, path)
            except FileExistsError:
                pass
    if path.read_bytes() != data:
        raise ValueError(f"Previous proof replay used different inputs: {path.name}")


def replay_runtime(verify_only):
    runtime = {"platform": sys.platform, "python": sys.version.split()[0], "verify_only": verify_only,
               "inputs_sha256": {name: sha(ROOT / name) for name in RUNTIME_INPUTS}}
    if not verify_only:
        prefix = Path(subprocess.check_output(["lean", "--print-prefix"], cwd=ROOT, text=True).strip())
        lean, lake = prefix / "bin/lean", prefix / "bin/lake"
        sandbox = Path(shutil.which("bwrap")).resolve(strict=True)
        runtime.update(lean_version=subprocess.check_output([lean, "--version"], text=True).strip(),
                       lean_sha256=sha(lean), lake_sha256=sha(lake),
                       bubblewrap_version=subprocess.check_output([sandbox, "--version"], text=True).strip(),
                       bubblewrap_sha256=sha(sandbox))
    return runtime


def run_job(job, output, runtime):
    verify_only = runtime["verify_only"]
    directory = output / job["bundle"].name.removesuffix(".tar.gz")
    directory.mkdir(exist_ok=True)
    identity = {key: job[key] for key in ("config", "mode", "wrappers", "published", "archive_sha256", "receipt_sha256")}
    identity["exports"] = proof_member_pins(job["exports"])
    receipt = (job["receipt"].relative_to(ROOT).as_posix() if job["receipt_option"] == "--native-receipt"
               else job["receipt"].name)
    args = replay_arguments(job["bundle"].name, job["receipt_option"], receipt, job["mode"], verify_only)
    identity.update(config_sha256=sha(ROOT / job["config"]), runtime=runtime, command=["python3", "-B", REPLAY, *args])
    input_path = directory / "input.json"
    write_exact(input_path, identity)
    input_sha = sha(input_path)
    for record in sorted(directory.glob("attempt-*.json")):
        old = json.loads(record.read_bytes())
        log = directory / (record.stem + ".log")
        if (old["input_sha256"] != input_sha or old["log_sha256"] != sha(log)
                or old["status"] != terminal_status(job, log, old["exit_code"], verify_only)):
            raise ValueError(f"Retained Comparator attempt changed: {record.name}")
        if old["status"] != "unaccepted":
            return old["status"]

    number = 1
    while (log := directory / f"attempt-{number:03d}.log").exists():
        number += 1
    command = [sys.executable, "-B", str(ROOT / REPLAY), *replay_arguments(
        str(job["bundle"]), job["receipt_option"], str(job["receipt"]), job["mode"], verify_only)]
    with log.open("xb") as stream:
        result = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT)
    status = terminal_status(job, log, result.returncode, verify_only)
    write_exact(log.with_suffix(".json"), {"status": status, "exit_code": result.returncode,
                "input_sha256": input_sha, "log_sha256": sha(log)})
    return status


def main(args):
    require_sandbox(args.verify_only)
    jobs = roster_jobs(args.roster.resolve(strict=True), args.roster_sha256)
    if args.v55_transfer:
        jobs.append(v55_job(args.v55_transfer.resolve(strict=True), args.v55_transfer_sha256))
    verify_roster(jobs, reuse_native_kernels=args.reuse_native_kernels)
    output = args.output.resolve()
    output.mkdir(exist_ok=True)
    runtime = replay_runtime(args.verify_only)
    failures = 0
    for job in jobs:
        status = run_job(job, output, runtime)
        failures += status == "unaccepted"
        print(f"{job['config']}: {status} ({len(job['published'])} declarations)", flush=True)
    return int(bool(failures))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("roster", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--roster-sha256", required=True)
    parser.add_argument("--verify-only", action="store_true", help="Check only the delivered archive and proof bytes")
    parser.add_argument("--reuse-native-kernels", action="store_true",
                        help="Use Lean default for a Linux job when all six native modes accepted its exact pair")
    parser.add_argument("--v55-transfer", type=Path)
    parser.add_argument("--v55-transfer-sha256")
    args = parser.parse_args()
    if bool(args.v55_transfer) != bool(args.v55_transfer_sha256):
        parser.error("The optional V55 transfer requires its exact SHA-256")
    raise SystemExit(main(args))
