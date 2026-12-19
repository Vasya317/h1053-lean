"""Validate the portable V55 export and native replay evidence."""

from hashlib import sha256
import json
from pathlib import Path
import re

from verify import ROOT, sha


CONFIG = "comparator/archived/mixed-b9.json"
BASELINE = "docs/verification/theorem-1-2-export-attempt-v1.json"
BASE_PIN = "docs/verification/theorem-9-5-native-proof-replay-v1.json"
RECOVERY_PIN = "docs/verification/two-late-newer-kernels-v1.json"
NANODA_STACK_PIN = "docs/verification/theorem-1-2-nanoda-stack-pin-v1.json"
TYPE_CHECKER = "scripts/compare-proof-exports.lean"
DEFINITION_CHECKER = "scripts/compare-export-definition-closure.lean"
TYPE_VERDICT = "PASS: exact statement, exact bodies of conclusion definitions and allowed solution axioms"
SOLUTION = "EXPORTS/solution.ndjson"
PAIR_ARGUMENTS = ["EXPORTS/challenge.ndjson", SOLUTION, f"CHECKOUT/{CONFIG}"]
KERNELS = ("lean-default", "lean-paranoid", "lean4lean", "nanoda", "con-leche", "con-ron")
COMMANDS = {
    "local-comparison": ["lean.exe", "-j", "1", "--load-dynlib", "CHECKER_BIN/libLake_shared.dll",
                         "--run", TYPE_CHECKER, *PAIR_ARGUMENTS],
    "definition-closure": ["lean.exe", "-j", "1", "--trust=0", "-DwarningAsError=true", "--load-dynlib",
                           "CHECKER_BIN/libLake_shared.dll", "--run", f"CHECKOUT/{DEFINITION_CHECKER}", *PAIR_ARGUMENTS],
    "lean-default": ["leanchecker.exe", "--silent", "--from-export", SOLUTION],
    "lean-paranoid": ["leanchecker-paranoid.exe", "--silent", "--from-export", SOLUTION],
    "lean4lean": ["lean4lean.exe", "--import", SOLUTION],
    "nanoda": ["nanoda_bin.exe", "OUTPUT/nanoda.json"],
    "con-leche": ["con-leche.exe", SOLUTION],
    "con-ron": ["con-ron.exe", SOLUTION],
}
VERIFIED = {"con-leche", "con-ron"}


def load(relative):
    return json.loads((ROOT / relative).read_bytes())


def valid_assembled_pair(exports, graph, challenge):
    merged = graph["merge_checkpoint"]
    return (set(exports) == {"challenge", "solution"}
            and exports["challenge"] == {key: challenge[key] for key in ("size_bytes", "sha256")}
            and exports["solution"] == {"size_bytes": merged["bytes"], "sha256": merged["sha256"]}
            and graph["validated_frames"] > 0 and merged["cursor"] == graph["validated_frames"] + 1
            and all(type(proof["size_bytes"]) is int and proof["size_bytes"] > 0
                    and re.fullmatch(r"[a-f0-9]{64}", proof["sha256"]) for proof in exports.values()))


def verify_v55_exports(path):
    receipt = json.loads(path.read_bytes())
    run = receipt.pop("verification")
    graph = receipt.pop("assembly_lineage")
    baseline = load(BASELINE)
    transcript = (path.parent / run["log"]).resolve(strict=True)
    command = ["python", "-B", "scripts/replay_comparator.py", receipt["archive"]["file"], "--v55-transfer",
               f"docs/verification/{path.name}", "--verify-only"]
    if (transcript.parent != (path.parent / "logs").resolve(strict=True)
            or run["exit_code"] != 0 or sha(transcript) != run["sha256"]
            or run["command"] != command
            or receipt["schema"] != "h1053-v55-proof-transfer-v1" or receipt["sandboxed_comparator"] != "not_run"
            or receipt["original_attempt_sha256"] != sha(ROOT / BASELINE)
            or run["lean_commit"] != baseline["lean_commit"]
            or not valid_assembled_pair(receipt["exports"], graph, baseline["export"]["challenge"])):
        raise ValueError("The V55 export receipt differs from the original Challenge, assembly or transfer log")
    payload = (json.dumps(receipt, indent=2) + "\n").encode("utf-8")
    if sha256(payload).hexdigest() != run["transfer_receipt_sha256"]:
        raise ValueError("The original V55 transfer receipt digest differs")
    trace = transcript.read_text(encoding="utf-8-sig")
    start = trace.find("\n{\n")
    if start < 0:
        raise ValueError("The transfer transcript lacks its exact export metadata")
    observed, _ = json.JSONDecoder().raw_decode(trace, start + 1)
    markers = {f"PASS: {name}.ndjson SHA-256, {proof['size_bytes']} bytes" for name, proof in receipt["exports"].items()}
    if observed != receipt or not markers <= set(trace.splitlines()):
        raise ValueError("The transfer transcript does not attest both exact proof members")
    return receipt


def observed_verdict(name, text, closure):
    if name == "local-comparison":
        return TYPE_VERDICT in text.splitlines()
    if name == "definition-closure":
        return closure in text.splitlines()
    if name == "lean4lean":
        return bool(re.search(r"(?m)^checked [1-9]\d* declarations\s*$", text))
    if name in VERIFIED:
        return bool(re.search(rf"(?m)^{name}: accepted [1-9]\d* declarations \(--verified\)(?:\s|$)", text))
    return True


def verify_v55_solution_axioms(path, transfer):
    receipt = json.loads(path.read_bytes())
    report, run = receipt["report"], receipt["run"]
    scanner = "scripts/check_v55_export_axioms.py"
    config = load(CONFIG)
    transcript = (path.parent / run["log"]).resolve(strict=True)
    if (receipt["schema"] != "h1053-v55-solution-axiom-inventory-v1"
            or report["member"] != "solution" or report["input"] != transfer["exports"]["solution"]
            or report["assembly_sha256"] != transfer["assembly_sha256"] or report["config_sha256"] != sha(ROOT / CONFIG)
            or run["command"] != ["python", "-B", scanner, SOLUTION] or run["scanner_sha256"] != sha(ROOT / scanner)
            or transcript.parent != (path.parent / "logs").resolve(strict=True) or sha(transcript) != run["sha256"]
            or run["exit_code"] != 0):
        raise ValueError("The V55 axiom inventory differs from the exact Solution or its replay")
    axioms = report["axioms"]
    names = [".".join(row["segments"]) for row in axioms]
    offsets = [row["byte_offset"] for row in axioms]
    if (report["all_exported_axioms_permitted"] is not True
            or type(report["name_records"]) is not int or report["name_records"] <= 0
            or len(names) != len(set(names)) or set(names) != set(config["permitted_axioms"])
            or offsets != sorted(set(offsets))
            or any(type(offset) is not int or not 0 <= offset < report["input"]["size_bytes"] for offset in offsets)
            or any(row["permitted"] is not True for row in axioms)):
        raise ValueError("The recorded Solution axioms differ from the permitted inventory")
    trace = transcript.read_text(encoding="utf-8-sig")
    header = (f"Read-only axiom inventory: Python {run['python']}, one logical processor "
              f"(affinity {run['cpu_affinity_mask']}), cap {run['memory_cap_mib']} MiB")
    peaks = (f"Peak sampled working-set sum: {run['peak_working_set_mib']:.1f} MiB; "
             f"Windows job memory peak counter: {run['peak_commit_mib']:.1f} MiB")
    printed, _ = json.JSONDecoder().raw_decode(trace, trace.index("\n{\n") + 1)
    if (printed != report or not {header, peaks} <= set(trace.splitlines())
            or int(run["cpu_affinity_mask"], 16).bit_count() != 1
            or not 0 < max(run["peak_working_set_mib"], run["peak_commit_mib"]) <= run["memory_cap_mib"]):
        raise ValueError("The V55 axiom inventory transcript differs from its receipt")
    return names


def valid_memory_cap(usage, text):
    prefix = "H1053 adaptive memory: "
    snapshots = [json.loads(line.removeprefix(prefix)) for line in text.splitlines() if line.startswith(prefix)]
    cap = usage["memory_cap_mib"]
    snapshot = usage.get("adaptive_memory")
    if snapshot is None:
        return not snapshots and cap <= 24576
    if snapshots != [snapshot] or snapshot["limit_percent"] != 70 or snapshot["reserve_mib"] != 4096:
        return False
    total, available, commit = (
        snapshot[key] for key in ("total_physical_bytes", "available_physical_bytes", "available_commit_bytes")
    )
    if any(type(value) is not int for value in (total, available, commit)):
        return False
    mib = 1024 ** 2
    reserve = 4096 * mib
    caps = re.findall(r"(?m)^Windows hard caps active: CPU ([0-9]+)%, committed job memory ([0-9]+) MiB$", text)
    peaks = re.findall(r"(?m)^Peak sampled working-set sum: ([0-9.]+) MiB; "
                       r"Windows job memory peak counter: ([0-9.]+) MiB$", text)
    return (0 <= available <= total and total > 0 and commit >= 0
            and 0 < cap == min(total * 70 // 100, available - reserve, commit - reserve) // mib
            and caps == [("50", str(cap))] and len(peaks) == 1
            and tuple(map(float, peaks[0])) == (usage["peak_working_set_mib"], usage["peak_commit_mib"])
            and not any(line.startswith("Job working sets reached the ") for line in text.splitlines()))


def validate_step(folder, step, name, pins, version, exports, closure, *, recovered=False, explicit_stack=False):
    exe, *arguments = COMMANDS[name]
    if recovered:
        arguments = ["--verified", "--jobs=1", SOLUTION]
    if explicit_stack:
        if name != "nanoda" or recovered:
            raise ValueError("An explicit stack is only recorded for the NanoDa retry")
        arguments = ["OUTPUT/nanoda-newer-explicit-stack.json"]
    allowed = [[f"CHECKER_BIN/{exe}", *arguments]]
    if name == "lean4lean":
        allowed.append([f"CHECKER_BIN/{exe}", "--verbose", *arguments])
    if name in {"lean-default", "lean-paranoid"} and arguments[0] == "--silent":
        allowed.append([f"CHECKER_BIN/{exe}", *arguments[1:]])
    if name in VERIFIED:
        allowed.extend([f"CHECKER_BIN/{exe}", "--verified", f"--jobs={workers}", "--progress=8192", SOLUTION]
                       for workers in (4, 6, 8))
        if recovered:
            allowed.extend([f"CHECKER_BIN/{exe}", "--verified", f"--jobs={workers}", "--progress=10s", SOLUTION]
                           for workers in (4, 6, 8))
    transcript = (folder / step["log"]).resolve(strict=True)
    if (transcript.parent != (folder / "logs").resolve(strict=True) or sha(transcript) != step["log_sha256"]
            or step["command"] not in allowed or step["lean_distribution"] != version
            or step["binary_sha256"] != pins[exe]
            or step["proof_binding"] not in {"sha256_before_and_after", "windows_read_share_and_sha256"}
            or step["export_pair_sha256"] != {kind: proof["sha256"] for kind, proof in exports.items()}):
        raise ValueError(f"V55 replay input, command or transcript differs: {name}")
    text = transcript.read_text(encoding="utf-8-sig")
    usage = step["resource_usage"]
    within_limit = (usage is not None and usage["cpu_cap_percent"] == 50
                    and 0 < usage["peak_commit_mib"] <= usage["memory_cap_mib"]
                    and valid_memory_cap(usage, text)
                    and not usage["working_set_ceiling_reached"])
    accepted = step["exit_code"] == 0 and within_limit and observed_verdict(name, text, closure)
    if explicit_stack:
        accepted = accepted and bool(re.search(
            r"(?m)^Checked [1-9]\d* declarations with no typechecker errors(?:,|[.\s]*$)", text))
    if step["status"] != ("accepted" if accepted else "unaccepted"):
        raise ValueError(f"V55 replay status contradicts its transcript or execution record: {name}")
    return accepted, text


def verify_v55_comparison_attempt(path, exports):
    receipt = json.loads(path.read_bytes())
    step = receipt["step"]
    pins = load(BASE_PIN)
    if (receipt["schema"] != "h1053-v55-comparison-resource-attempt-v1"
            or receipt["configuration"] != CONFIG or receipt["result"] != "allocation_failure"
            or receipt["inputs_sha256"] != {name: sha(ROOT / name) for name in (CONFIG, TYPE_CHECKER)}):
        raise ValueError("The V55 comparison attempt has different inputs")
    accepted, trace = validate_step(path.parent, step, "local-comparison", pins["binary_sha256"],
                                    pins["lean_version"], exports, "")
    usage = step["resource_usage"]
    header = f"Windows hard caps active: CPU 50%, committed job memory {usage['memory_cap_mib']} MiB"
    peak = (f"Peak sampled working-set sum: {usage['peak_working_set_mib']:.1f} MiB; "
            f"Windows job memory peak counter: {usage['peak_commit_mib']:.1f} MiB")
    if (accepted or step["exit_code"] != 4294967295 or usage["cpu_cap_percent"] != 50
            or usage["memory_cap_mib"] != 24576 or usage["peak_commit_mib"] < usage["memory_cap_mib"]
            or usage["working_set_ceiling_reached"] or TYPE_VERDICT in trace.splitlines()
            or not {header, peak, "INTERNAL PANIC: out of memory"} <= set(trace.splitlines())):
        raise ValueError("The V55 comparison transcript does not substantiate its allocation failure")


def verify_v55_definition_prefix(path, exports):
    receipt = json.loads(path.read_bytes())
    cfg, pins = load(CONFIG), load(BASE_PIN)
    extractor = "scripts/extract_v55_definition_prefix.py"
    checker = "scripts/compare-v55-definition-prefix.lean"
    type_checker = "scripts/compare_v55_wrapper_type.py"
    prefix_path = "EXPORTS/solution-prefix.ndjson"
    prefix = receipt["prefix"]
    prefix_command = ["python", "-B", extractor, SOLUTION, f"docs/verification/{path.name}", prefix_path]
    run = receipt["run"]
    compare_command = ["lean", "-j", "1", "--trust=0", "-DwarningAsError=true", "--load-dynlib",
                       "CHECKER_BIN/libLake_shared.dll", "--run", checker, PAIR_ARGUMENTS[0], prefix_path, CONFIG]
    if (receipt["schema"] != "h1053-v55-definition-closure-v1" or receipt["exports"] != exports
            or receipt["configuration"] != CONFIG or receipt["prefix_reproduction"] != prefix_command
            or receipt["inputs_sha256"] != {name: sha(ROOT / name) for name in (CONFIG, checker, extractor, type_checker)}
            or type(prefix["size_bytes"]) is not int or not 0 < prefix["size_bytes"] < exports["solution"]["size_bytes"]
            or not re.fullmatch(r"[a-f0-9]{64}", prefix["sha256"])
            or not re.fullmatch(r"[a-f0-9]{64}", receipt["challenge_closure_sha256"])
            or type(prefix["matched_records"]) is not int or type(receipt["challenge_closure_count_with_wrapper"]) is not int
            or not 0 < prefix["matched_records"] < receipt["challenge_closure_count_with_wrapper"]
            or run["command"] != compare_command or run["lean_version"] != pins["lean_version"]):
        raise ValueError("The V55 definition comparison inputs differ")
    type_run = receipt["type_comparison"]
    logs = (path.parent / "logs").resolve(strict=True)
    type_log = (path.parent / type_run["log"]).resolve(strict=True)
    run_log = (path.parent / run["log"]).resolve(strict=True)
    if (type_log.parent != logs or run_log.parent != logs or type_run["sha256"] != sha(type_log)
            or run["sha256"] != sha(run_log) or type_run["exit_code"] != 0 or run["exit_code"] != 0
            or type_run["command"] != ["python", "-B", type_checker,
                                       "docs/verification/theorem-1-2-v55-exports-v1.json", "EXPORTS"]):
        raise ValueError("The V55 definition and wrapper comparison transcripts differ")
    type_report = json.loads(type_log.read_bytes())
    if (type_report["exports"] != exports or type_report["kind"] != "thm"
            or [type_report["wrapper"]["name"]] != cfg["theorem_names"]
            or len(type_report["wrapper"]["levels"]) != 2 or set(type_report["declaration_sha256"]) != set(exports)
            or any(not re.fullmatch(r"[a-f0-9]{64}", digest) for digest in (
                *type_report["wrapper"]["levels"], type_report["wrapper"]["type"], *type_report["declaration_sha256"].values()))
            or type_report.pop("proof_binding") != "windows_read_share_and_sha256"
            or type_run["expected_replay_sha256"] != sha256((json.dumps(type_report, indent=2) + "\n").encode()).hexdigest()):
        raise ValueError("The V55 wrapper type transcript or expected replay digest differs")
    marker = f"PASS: exact V55 transitive definition and theorem-type dependency closure ({len(cfg['definition_names'])} definitions)"
    cap = f"Windows hard caps active: CPU {run['cpu_cap_percent']}%, committed job memory {run['memory_cap_mib']} MiB"
    peak = (f"Peak sampled working-set sum: {run['peak_working_set_mib']:.1f} MiB; "
            f"Windows job memory peak counter: {run['peak_commit_mib']:.1f} MiB")
    lines = run_log.read_text(encoding="utf-8-sig").splitlines()
    markers = {marker, cap, peak, run["lean_version"], f"Command: {json.dumps(compare_command)}",
               "Verified input identities after run. Exit code: 0", f"Input binding: {run['proof_binding']}",
               f"Input: challenge.ndjson {exports['challenge']['size_bytes']} bytes SHA-256 {exports['challenge']['sha256']}",
               f"Input: v55-definition-closure-solution-prefix-v1.ndjson {prefix['size_bytes']} bytes SHA-256 {prefix['sha256']}"}
    markers.update(f"Input: {observed_name} {(ROOT / name).stat().st_size} bytes SHA-256 {receipt['inputs_sha256'][name]}"
                   for name, observed_name in ((CONFIG, "mixed-b9.json"), (checker, "compare_v55_definition_prefix.lean")))
    binary_pins = {name: pins["binary_sha256"][name] for name in ("lean.exe", "libLake_shared.dll")}
    observed_binaries = dict(re.findall(r"(?m)^Input: (lean\.exe|libLake_shared\.dll) [1-9]\d* bytes SHA-256 ([a-f0-9]{64})$",
                                       "\n".join(lines)))
    if (run["cpu_cap_percent"] != 50 or run["memory_cap_mib"] != 8192
            or not 0 < run["peak_working_set_mib"] <= run["memory_cap_mib"]
            or not 0 < run["peak_commit_mib"] <= run["memory_cap_mib"]
            or observed_binaries != binary_pins
            or run["proof_binding"] != "windows_read_share_and_sha256" or not markers <= set(lines)):
        raise ValueError("The V55 definition comparison lacks exact input pins or a capped terminal PASS")


def recoverable_verified_kernel(step, transcript):
    usage = step["resource_usage"] or {}
    return step["exit_code"] != 0 and (
        "fuel exhausted:" in transcript or
        (("has overflowed its stack" in transcript or "INTERNAL PANIC: out of memory" in transcript)
         and usage.get("adaptive_memory")
         and usage["peak_commit_mib"] >= usage["memory_cap_mib"] - 1)
    )


def verify_v55_native(path):
    receipt = json.loads(path.read_bytes())
    baseline, cfg, pins = (load(relative) for relative in (BASELINE, CONFIG, BASE_PIN))
    nano_threads = receipt["nanoda_config"].get("num_threads")
    expected = baseline["export"]["challenge"]
    exports = receipt["exports"]
    inputs = receipt["inputs_sha256"]
    graph = receipt["assembly_lineage"]
    pinned_inputs = {**baseline["inputs_sha256"], TYPE_CHECKER: sha(ROOT / TYPE_CHECKER),
                     DEFINITION_CHECKER: sha(ROOT / DEFINITION_CHECKER)}
    if RECOVERY_PIN in inputs:
        pinned_inputs[RECOVERY_PIN] = sha(ROOT / RECOVERY_PIN)
    if (receipt["schema"] != "h1053-v55-portable-native-v1" or receipt["sandboxed_comparator"] != "not_run"
            or receipt["configuration"] != CONFIG or receipt["baseline_attempt_sha256"] != sha(ROOT / BASELINE)
            or receipt["binary_pin_sha256"] != sha(ROOT / BASE_PIN)
            or receipt["published_declaration"] != baseline["archived_declaration"]
            or [receipt["wrapper"]] != cfg["theorem_names"] or receipt["wrapper"] != baseline["comparison_target"]
            or not valid_assembled_pair(exports, graph, expected) or set(receipt["steps"]) != COMMANDS.keys()
            or inputs != pinned_inputs
            or any(sha(ROOT / name) != digest for name, digest in inputs.items())
            or type(nano_threads) is not int or nano_threads not in (1, 4)
            or receipt["nanoda_config"] != {"use_stdin": False, "export_file_path": SOLUTION,
                                             "permitted_axioms": cfg["permitted_axioms"],
                                             "unpermitted_axiom_hard_error": True, "num_threads": nano_threads,
                                             "nat_extension": True, "string_extension": True}):
        raise ValueError("The portable V55 receipt identifies a different proof, source, or required check set")
    closure = f"PASS: {len(cfg['theorem_names'])} theorem types and {len(cfg['definition_names'])} definition dependency closures"
    accepted = set()
    for name, step in receipt["steps"].items():
        original = step.get("original_attempt")
        if original is None:
            passed, _ = validate_step(path.parent, step, name, pins["binary_sha256"], pins["lean_version"], exports, closure)
        else:
            before, text = validate_step(path.parent, original, name, pins["binary_sha256"], pins["lean_version"], exports, closure)
            if name not in VERIFIED or before or not recoverable_verified_kernel(original, text) or RECOVERY_PIN not in inputs:
                raise ValueError(f"The later checker does not follow a pinned V55 resource failure: {name}")
            recovered = load(RECOVERY_PIN)
            passed, _ = validate_step(path.parent, step, name, recovered["checker_sha256"],
                                      recovered["checker_distribution"], exports, closure, recovered=True)
        if passed:
            accepted.add(name)
    if receipt["result"] != ("native_replay_accepted" if accepted == COMMANDS.keys() else "native_replay_incomplete"):
        raise ValueError("The portable V55 result does not account for the individual checker statuses")
    return receipt, accepted


def verify_v55_kernel_mode(path, mode, transfer):
    receipt = json.loads(path.read_bytes())
    cfg, pins = load(CONFIG), load(BASE_PIN)
    exports = transfer["exports"]
    if (mode not in KERNELS or path.stem != mode or receipt["schema"] != "h1053-v55-kernel-mode-v1"
            or receipt["mode"] != mode or receipt["exports"] != exports or receipt["configuration"] != CONFIG
            or receipt["configuration_sha256"] != sha(ROOT / CONFIG)
            or receipt["assembly_sha256"] != transfer["assembly_sha256"] or receipt["binary_pin_sha256"] != sha(ROOT / BASE_PIN)
            or not re.fullmatch(r"[a-f0-9]{64}", receipt["native_runs_sha256"])):
        raise ValueError(f"The individual V55 kernel receipt identifies a different run: {mode}")
    step = receipt["step"]
    original = step.get("original_attempt")
    stack_retry = mode == "nanoda" and original is not None
    if mode == "nanoda":
        nano = receipt["original_nanoda_config"] if stack_retry else receipt["nanoda_config"]
        nano_digest = receipt["original_nanoda_config_sha256"] if stack_retry else receipt["nanoda_config_sha256"]
        threads = nano.get("num_threads")
        if (type(threads) is not int or threads not in (1, 4)
                or not re.fullmatch(r"[a-f0-9]{64}", nano_digest)
                or nano != {"use_stdin": False, "export_file_path": SOLUTION,
                            "permitted_axioms": cfg["permitted_axioms"], "unpermitted_axiom_hard_error": True,
                            "num_threads": threads, "nat_extension": True, "string_extension": True}):
            raise ValueError("The individual NanoDa replay configuration differs")
    if original is None:
        if receipt["recovery_pin_sha256"] is not None:
            raise ValueError(f"Unexpected recovery pin for the individual checker: {mode}")
        accepted, _ = validate_step(path.parent, step, mode, pins["binary_sha256"], pins["lean_version"], exports, "")
    else:
        before, text = validate_step(path.parent, original, mode, pins["binary_sha256"], pins["lean_version"], exports, "")
        if stack_retry:
            recovery = load(NANODA_STACK_PIN)
            recovered_threads = receipt["nanoda_config"]["num_threads"]
            if (before or "has overflowed its stack" not in text or threads != 1
                    or type(recovered_threads) is not int or recovered_threads not in (1, 2)
                    or receipt["recovery_pin_sha256"] != sha(ROOT / NANODA_STACK_PIN)
                    or recovery != {"schema": "h1053-nanoda-stack-pin-v1",
                                    "checker_distribution": load(RECOVERY_PIN)["checker_distribution"],
                                    "official_archive_sha256": "4b3640dca9ec9e21a731866ddbd1281c3aa27f50b625f766d4d0c982d7cfe36a",
                                    "checker_sha256": {"nanoda_bin.exe": "f50fea903a8b44bb6f713fa973d10933194fe4873f085e780df5b470117d7c00"},
                                    "stack_size_bytes": 128 * 1024 * 1024}
                    or not re.fullmatch(r"[a-f0-9]{64}", receipt["nanoda_stack_terminal_sha256"])
                    or not re.fullmatch(r"[a-f0-9]{64}", receipt["nanoda_config_sha256"])
                    or receipt["nanoda_config"] != {**nano, "num_threads": recovered_threads, "stack_size_bytes": recovery["stack_size_bytes"],
                                                     "print_success_message": True, "pp_to_stdout": True}):
                raise ValueError("The explicit-stack NanoDa receipt does not match the pinned original failure")
            accepted, _ = validate_step(path.parent, step, mode, recovery["checker_sha256"],
                                        recovery["checker_distribution"], exports, "", explicit_stack=True)
        else:
            if (mode not in VERIFIED or before or not recoverable_verified_kernel(original, text)
                    or receipt["recovery_pin_sha256"] != sha(ROOT / RECOVERY_PIN)):
                raise ValueError(f"The individual checker does not match the recorded recovery path: {mode}")
            recovery = load(RECOVERY_PIN)
            accepted, _ = validate_step(path.parent, step, mode, recovery["checker_sha256"],
                                        recovery["checker_distribution"], exports, "", recovered=True)
    if not accepted:
        raise ValueError(f"No successful terminal kernel verdict to register: {mode}")
