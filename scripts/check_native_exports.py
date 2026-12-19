"""Verify an H1053 export pair and optionally run the recorded Windows kernels."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from verify import ROOT, sha


KERNELS = (
    "lean-default", "lean-paranoid", "lean4lean", "nanoda", "con-leche", "con-ron",
)
SUPPLEMENTAL_KERNELS = frozenset({"con-leche", "con-ron"})


def verify_exports(receipt, directory):
    if receipt["schema"] != "h1053-native-proof-replay-v1":
        raise ValueError("Unsupported native replay receipt")
    for kind in ("challenge", "solution"):
        expected = receipt["exports"][kind]
        path = directory / (kind + ".ndjson")
        if path.stat().st_size != expected["size_bytes"] or sha(path) != expected["sha256"]:
            raise ValueError(f"{kind} export size or SHA-256 differs")
        print(f"PASS: {kind} export SHA-256 {expected['sha256']}", flush=True)


def verify_binary_pins(pins, bindir):
    for binary, expected in pins.items():
        if Path(binary).name != binary or sha(bindir / binary) != expected:
            raise ValueError(f"Recorded executable or library SHA-256 differs: {binary}")


def verify_native_inputs(receipt, bindir):
    for name, digest in receipt["inputs_sha256"].items():
        if sha(ROOT / name) != digest:
            raise ValueError(f"Repository input differs: {name}")
    verify_binary_pins(receipt["binary_sha256"], bindir)


def verify_supplemental_receipt(baseline_path, baseline, supplemental_path):
    supplemental = json.loads(supplemental_path.read_bytes())
    run = supplemental["run"]
    if (supplemental["schema"] != "h1053-two-late-newer-kernels-v1"
            or supplemental["platform"] != baseline["platform"]
            or supplemental["export_toolchain"] != baseline["toolchain"]
            or run["exit_code"] != 0
            or sha(supplemental_path.parent / run["log"]) != run["sha256"]
            or sha(baseline_path) != run["inputs_sha256"].get(f"docs/verification/{baseline_path.name}")):
        raise ValueError("The supplemental receipt does not match the baseline receipt and log")
    targets = [row for row in supplemental["targets"].values() if row["baseline_receipt"] == baseline_path.name]
    if len(targets) != 1:
        raise ValueError("Expected one supplemental target for this baseline receipt")
    target, = targets
    unsuccessful = {name for name, phase in baseline["kernels"].items() if phase["exit_code"] != 0}
    if (baseline["result"] != "partial" or unsuccessful != SUPPLEMENTAL_KERNELS
            or target["published_declarations"] != baseline["published_declarations"]
            or any(target[kind + "_sha256"] != baseline["exports"][kind]["sha256"]
                   for kind in ("challenge", "solution"))):
        raise ValueError("The supplemental target does not cover the same declarations, exports and failed modes")
    checkers = target["checkers"]
    if (checkers.keys() != SUPPLEMENTAL_KERNELS
            or supplemental["checker_sha256"].keys() != {name + ".exe" for name in SUPPLEMENTAL_KERNELS}
            or any(step["exit_code"] != 0
                   or step["command"] != [name + ".exe", "--verified", "--jobs=1", "<solution.ndjson>"]
                   for name, step in checkers.items())):
        raise ValueError("The supplemental receipt does not record both successful verified-mode commands")
    return supplemental, checkers


def replay(receipt, directory, bindir, supplemental=None):
    verify_native_inputs(receipt, bindir)
    solution = directory / "solution.ndjson"
    config = json.loads((ROOT / receipt["config"]).read_bytes())
    unsuccessful = False
    alternate_bin, replacements = supplemental if supplemental else (None, {})
    with TemporaryDirectory(prefix="h1053-nanoda-") as temp:
        nanoda = Path(temp) / "nanoda.json"
        nanoda.write_text(json.dumps({
            "use_stdin": False, "export_file_path": str(solution), "num_threads": 1,
            "permitted_axioms": config["permitted_axioms"], "unpermitted_axiom_hard_error": False,
            "nat_extension": True, "string_extension": True,
        }), encoding="utf-8")
        env = os.environ.copy()
        env["LEAN_NUM_THREADS"] = "1"
        env["LEAN_ABORT_ON_PANIC"] = "1"
        phases = [("local comparison", receipt["local_comparison"]),
                  *((name, receipt["kernels"][name]) for name in KERNELS)]
        for name, phase in phases:
            replacement = name in replacements
            phase_bin = alternate_bin if replacement else bindir
            phase = replacements[name] if replacement else phase
            cmd = phase["command"]
            executable = phase_bin / cmd[0]
            if not replacement and cmd[0] not in receipt["binary_sha256"]:
                raise ValueError(f"Checker binary hash missing: {cmd[0]}")
            if sha(solution) != receipt["exports"]["solution"]["sha256"]:
                raise ValueError("Solution export changed between phases")
            if name == "local comparison":
                challenge = directory / "challenge.ndjson"
                if sha(challenge) != receipt["exports"]["challenge"]["sha256"]:
                    raise ValueError("Challenge export changed before comparison")
            args = []
            for arg in cmd[1:]:
                if arg == "OUTPUT/nanoda.json":
                    args.append(str(nanoda))
                elif arg.startswith("OUTPUT/"):
                    args.append(str(directory / Path(arg).name))
                elif arg == "<solution.ndjson>":
                    args.append(str(solution))
                elif arg == "libLake_shared.dll":
                    args.append(str(phase_bin / arg))
                else:
                    args.append(arg)
            phase_env = dict(env, PATH=str(phase_bin) + os.pathsep + env["PATH"])
            options = ({"stdout": subprocess.PIPE, "stderr": subprocess.STDOUT, "encoding": "utf-8"}
                       if replacement else {})
            run = subprocess.run([executable, *args], cwd=ROOT, env=phase_env, **options)
            if replacement:
                print(run.stdout, end="", flush=True)
                verdict = rf"(?m)^{re.escape(name)}: accepted [1-9]\d* declarations \(--verified\)\s*$"
                if run.returncode == 0 and not re.search(verdict, run.stdout, re.IGNORECASE):
                    raise ValueError(f"{name}: verified acceptance was absent from the checker output")
            if run.returncode != phase["exit_code"]:
                raise ValueError(f"{name}: exit {run.returncode} differs from recorded exit {phase['exit_code']}")
            if run.returncode:
                unsuccessful = True
                print(f"{name}: recorded nonzero exit {run.returncode}", flush=True)
            else:
                print(f"PASS: {name}", flush=True)
    return int(unsuccessful)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("receipt", type=Path)
    cli.add_argument("export_directory", type=Path)
    cli.add_argument("--windows-bin", type=Path, help="Run the same pinned checker executables")
    cli.add_argument("--supplemental-receipt", type=Path, help="Use the recorded two-version replay")
    cli.add_argument("--supplemental-windows-bin", type=Path, help="Pinned newer verified checkers")
    cli.add_argument("--verify-only", action="store_true", help="Check all supplied inputs without running Lean")
    args = cli.parse_args()
    if bool(args.supplemental_receipt) != bool(args.supplemental_windows_bin) or (
            args.supplemental_receipt and not args.windows_bin):
        cli.error("Supply both supplemental paths together with --windows-bin")
    supplemental_run = None
    receipt = json.loads(args.receipt.read_bytes())
    directory = args.export_directory.resolve(strict=True)
    verify_exports(receipt, directory)
    if args.windows_bin is not None:
        bin_path = args.windows_bin.resolve(strict=True)
        if args.supplemental_receipt:
            supplemental, checkers = verify_supplemental_receipt(args.receipt, receipt, args.supplemental_receipt)
            alternate = args.supplemental_windows_bin.resolve(strict=True)
            verify_binary_pins(supplemental["dynamic_library_sha256"], alternate)
            verify_binary_pins(supplemental["checker_sha256"], alternate)
            print("PASS: the pinned supplemental verified checkers cover the two recorded unsuccessful modes", flush=True)
            supplemental_run = alternate, checkers
        if args.verify_only:
            verify_native_inputs(receipt, bin_path)
        else:
            raise SystemExit(replay(receipt, directory, bin_path, supplemental_run))
