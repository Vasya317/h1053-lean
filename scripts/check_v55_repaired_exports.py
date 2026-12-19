"""Verify the portable restored export lineage and its separate acceptance evidence."""

from hashlib import sha256
import json
from pathlib import Path
import re

from check_v55_native_receipt import verify_v55_exports
from repair_v55_solution import check_pin, validate_patch
from repair_v55_solution_v2 import validate_rank_patch
from verify import ROOT, sha


DOC = "docs/verification/"
FIRST = "theorem-1-2-v55-repaired-exports-v1.json"
SECOND = "theorem-1-2-v55-repaired-exports-v2.json"
TRANSFER = "theorem-1-2-v55-exports-v1.json"
PIN = "theorem-6-3-native-proof-replay-v1.json"
CONFIG = "comparator/archived/mixed-b9.json"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def load(path):
    return json.loads(path.read_bytes())


def require_digest(value):
    if not isinstance(value, str) or not re.fullmatch(r"[a-f0-9]{64}", value.lower()):
        raise ValueError("Invalid repair evidence digest")


def log_text(directory, row):
    path = (directory / row["log"]).resolve(strict=True)
    if path.parent != (directory / "logs").resolve(strict=True) or sha(path) != row["sha256"]:
        raise ValueError("A repair transcript differs or lies outside the evidence directory")
    text = path.read_text(encoding="utf-8-sig")
    if re.search(r"[\u0400-\u052f]", text):
        raise ValueError("Non-English content in the public repair transcript")
    return text


def check_source_modules(directory, modules, expected):
    if {row["module"] for row in modules} != expected or len(modules) != len(expected):
        raise ValueError("The fresh source module roster differs")
    for row in modules:
        if row["exit_code"] or row["elapsed_seconds"] <= 0 or row["source"] != row["module"].replace(".", "/") + ".lean":
            raise ValueError("A rebuilt module has an inconsistent source identity or verdict")
        require_digest(row["source_sha256"])
        base = row["source"].removesuffix(".lean")
        parts = {base + suffix for suffix in (".olean", ".olean.server", ".olean.private")}
        if set(row["old_objects_sha256"]) != parts or set(row["new_objects"]) != parts:
            raise ValueError("A repaired module lacks an exact object-part roster")
        for value in row["old_objects_sha256"].values():
            require_digest(value)
        for pin in row["new_objects"].values():
            check_pin(pin)
        cmd = row["command"]
        if cmd[:5] != ["LEAN_BIN/lean.exe", "-j", "1", "--trust=0", "-DwarningAsError=true"] or cmd[-1] != row["source"]:
            raise ValueError("A fresh source command differs")
        log_text(directory, row["transcript"])


def verify_v55_repaired_exports(path):
    directory = path.parent
    original_path, first_path = directory / TRANSFER, directory / FIRST
    original, first, final = verify_v55_exports(original_path), load(first_path), load(path)
    validate_patch(first)
    validate_rank_patch(first, final)
    if (first["original_transfer_receipt_sha256"] != sha(original_path)
            or first["original_assembly_sha256"] != original["assembly_sha256"]
            or final["original_transfer_receipt_sha256"] != sha(original_path)
            or first["original_solution"] != original["exports"]["solution"]
            or first["exports"]["challenge"] != original["exports"]["challenge"]
            or final["predecessor_repair_receipt_sha256"] != sha(first_path)
            or final["predecessor_assembly_sha256"] != first["repaired_assembly_sha256"]):
        raise ValueError("The exact public repair chain does not bind the transferred original pair")
    parts_path = directory / original["parts_manifest"]
    join_script = ROOT / "scripts/proof_bundle_parts.py"
    if (sha(parts_path) != original["parts_manifest_sha256"] or sha(join_script) != original["join_script_sha256"]):
        raise ValueError("The original export parts manifest or exact reconstruction script differs")
    from proof_bundle_parts import manifest_record
    parts = manifest_record(parts_path, original["parts_manifest_sha256"])
    if parts["archive"] != original["archive"]:
        raise ValueError("The original archive parts do not bind the exact proof export")
    for name in ("final_assembly_sha256", "predecessor_assembly_sha256"):
        require_digest(final[name])
    first_script = ROOT / "scripts/repair_v55_solution.py"
    second_script = ROOT / "scripts/repair_v55_solution_v2.py"
    if (first["reproduction"]["script_sha256"] != sha(first_script)
            or final["reproduction"]["first_script_sha256"] != sha(first_script)
            or final["reproduction"]["script_sha256"] != sha(second_script)):
        raise ValueError("The portable reconstruction code differs")
    expected_command = ["python", "-B", "scripts/repair_v55_solution_v2.py", "ORIGINAL/solution.ndjson",
                        DOC + FIRST, DOC + SECOND, "EXPORTS/solution.ndjson"]
    if final["reproduction"]["command"] != expected_command:
        raise ValueError("The exact complete reconstruction command differs")
    source = first["source_rebuild"]
    rank = final["source_rebuild"]
    old_application = load(directory / "theorem-1-2-reader-application-v1.json")["verified_closure"]
    if (source["original_stage"] != old_application["stage"]
            or source["original_terminal_manifest_sha256"] != old_application["terminal_manifest_sha256"]
            or source["lean_version"] != rank["lean_version"] or rank["checked_declaration_rows"] != 53
            or rank["fresh_data_receipt_sha256"] != source["original_source_build_receipt_sha256"]):
        raise ValueError("The source repair does not bind the verified V55 closure")
    packages = {row["name"]: row["rev"] for row in load(ROOT / "lake-manifest.json")["packages"]}
    if source["dependency_revisions"] != packages:
        raise ValueError("The reconstruction dependency revisions differ")
    module_prefix = "PublicationFormalization.H1053."
    check_source_modules(directory, source["modules"], {module_prefix + name for name in (
        "F05B9U6P7S5Data", "F05B9U6P8S3Data", "F05B9U6P8S4Data", "F05B9U6P9S1Data")})
    check_source_modules(directory, rank["modules"], {module_prefix + name for name in (
        "F05B9U6P7S5Rank", "F05B9U6P8S4Rank")})
    for row in rank["modules"]:
        require_digest(row["setup_sha256"])
        short = row["module"].rsplit(".", 1)[-1]
        if row["command"][5:7] != ["--setup", f"OVERLAY/{short}.setup.json"]:
            raise ValueError("A fresh rank module did not use the isolated verified data overlay")

    checks = final["affected_proof_checks"]
    roots = {f"_private.{module_prefix}{name}.0.PublicationFormalization.H1053.squares"
             for name in ("F05B9U6P7S5Rank", "F05B9U6P8S4Rank")}
    if {row["root"] for row in checks["checked_proofs"]} != roots or len(checks["checked_proofs"]) != 2:
        raise ValueError("The changed theorem proof closure roster differs")
    proof_by_file = {}
    pins = load(directory / PIN)["binary_sha256"]
    for row in checks["checked_proofs"]:
        check_pin(row)
        if set(row["axioms"]) != AXIOMS or row["declarations"] <= 0 or row["file"] in proof_by_file:
            raise ValueError("An affected proof closure axiom or declaration inventory differs")
        proof_by_file[row["file"]] = row
    observed = set()
    for row in checks["runs"]:
        mode = row["mode"]
        exe = {"lean-default": "leanchecker.exe", "lean4lean": "lean4lean.exe"}[mode]
        flags = ["--from-export"] if mode == "lean-default" else ["--verbose", "--import"]
        proof = proof_by_file[row["file"]]
        if (row["exit_code"] or not row["accepted"] or row["roots"] != [proof["root"]]
                or row["input_sha256"] != proof["sha256"] or row["checker_sha256"] != pins[exe]
                or row["command"] != [f"CHECKER_BIN/{exe}", *flags, f"AFFECTED_EXPORTS/{row['file']}"]):
            raise ValueError("A changed proof acceptance has inconsistent exact inputs")
        transcript = log_text(directory, row["transcript"])
        if mode == "lean-default":
            accepted = "kernel accepts the solution" in transcript
        else:
            accepted = re.findall(r"(?m)^checked ([1-9]\d*) declarations\s*$", transcript) == [str(row["expected_additions"])]
        if not accepted:
            raise ValueError("A changed proof acceptance lacks its terminal marker")
        observed.add((mode, row["file"]))
    if (len(checks["runs"]) != 4 or observed != {(mode, file) for mode in ("lean-default", "lean4lean") for file in proof_by_file}):
        raise ValueError("Both changed proof closures need both independent checks")

    replay = final["first_repair_reproduction"]
    if replay["exit_code"] or replay["output"] != first["exports"]["solution"]:
        raise ValueError("The first portable reconstruction did not reproduce its exact output")
    first_log = log_text(directory, replay["transcript"])
    expected = f"PASS: repaired Solution SHA-256 {replay['output']['sha256']}, {replay['output']['size_bytes']} bytes"
    if expected not in first_log.splitlines():
        raise ValueError("The first portable reconstruction lacks its exact hash terminal marker")
    return {"assembly_sha256": final["final_assembly_sha256"], "exports": final["exports"]}


def verify_portable_reproduction(path, transfer):
    receipt = load(path)
    final = path.parent / SECOND
    first = path.parent / FIRST
    run = receipt["run"]
    if (receipt["schema"] != "h1053-v55-portable-repair-reproduction-v2" or receipt["exports"] != transfer["exports"]
            or receipt["assembly_sha256"] != transfer["assembly_sha256"] or receipt["repair_receipt_sha256"] != sha(final)
            or receipt["first_repair_receipt_sha256"] != sha(first) or run["exit_code"] != 0
            or run["command"] != load(final)["reproduction"]["command"]
            or run["script_sha256"] != sha(ROOT / "scripts/repair_v55_solution_v2.py")):
        raise ValueError("The final portable reproduction is not bound to the exact repair and executable")
    text = log_text(path.parent, run["transcript"])
    expected = transfer["exports"]["solution"]
    markers = {f"PASS: original Solution SHA-256 {load(first)['original_solution']['sha256']}",
               f"PASS: first four-definition repair SHA-256 {load(first)['exports']['solution']['sha256']}",
               "PASS: two exact theorem body replacements and ten application expressions",
               f"PASS: final repaired Solution SHA-256 {expected['sha256']}, {expected['size_bytes']} bytes"}
    if not markers <= set(text.splitlines()):
        raise ValueError("The final portable reconstruction lacks its exact hash markers")


def verify_repaired_axioms(path, transfer):
    receipt = load(path)
    run, report = receipt["run"], receipt["report"]
    if (receipt["schema"] != "h1053-v55-repaired-solution-axioms-v2" or receipt["assembly_sha256"] != transfer["assembly_sha256"]
            or report["input"] != transfer["exports"]["solution"] or run["exit_code"]
            or run["scanner_sha256"] != sha(ROOT / "scripts/check_v55_export_axioms.py")
            or run["reproducer_sha256"] != sha(ROOT / "scripts/check_v55_repaired_axioms.py")
            or run["configuration_sha256"] != sha(ROOT / CONFIG)):
        raise ValueError("The repaired axiom inventory is not bound to its exact Solution and scanner")
    rows = report["axioms"]
    names = [".".join(row["segments"]) for row in rows]
    if (set(names) != AXIOMS or len(names) != len(AXIOMS) or not report["all_exported_axioms_permitted"]
            or any(not row["permitted"] or not 0 <= row["byte_offset"] < report["input"]["size_bytes"] for row in rows)):
        raise ValueError("The repaired complete Solution has an unexpected exported axiom")
    text = log_text(path.parent, run["transcript"])
    start = text.find("\n{\n")
    observed, _ = json.JSONDecoder().raw_decode(text, start + 1)
    if observed["report"] != report or observed["assembly_sha256"] != transfer["assembly_sha256"]:
        raise ValueError("The complete axiom scan transcript differs")
    return names


def verify_challenge_boundary(path, transfer):
    receipt = load(path)
    report, run = receipt["report"], receipt["run"]
    target, = load(ROOT / CONFIG)["theorem_names"]
    expected = transfer["exports"]["challenge"]
    axioms, inventory = report["axiom_inventory"], report["declaration_inventory"]
    names = [".".join(row["segments"]) for row in axioms["axioms"]]
    required = AXIOMS | {"sorryAx"}
    command = ["python", "-B", "scripts/check_v55_challenge_boundary.py", "EXPORTS/challenge.ndjson", DOC + SECOND]
    if (receipt["schema"] != "h1053-v55-challenge-boundary-v1" or receipt["assembly_sha256"] != transfer["assembly_sha256"]
            or receipt["repair_receipt_sha256"] != sha(path.parent / SECOND) or report["assembly_sha256"] != transfer["assembly_sha256"]
            or report["configuration_sha256"] != sha(ROOT / CONFIG)
            or report["challenge_source_sha256"] != sha(ROOT / "comparator/archived/MixedB9Challenge.lean")
            or report["target"] != target or axioms["input"] != expected or inventory["input"] != expected
            or run["exit_code"] or run["command"] != command
            or run["script_sha256"] != sha(ROOT / "scripts/check_v55_challenge_boundary.py")):
        raise ValueError("The complete Challenge boundary is not bound to the exact export and source")
    if (set(names) != required or len(names) != len(required) or not axioms["all_exported_axioms_permitted"]
            or any(not row["permitted"] or not 0 <= row["byte_offset"] < expected["size_bytes"] for row in axioms["axioms"])
            or report["placeholder_references"] != [{"declaration": target, "kind": "thm", "field": "value",
                                                     "references_sorryAx": True, "references_target": False}]
            or inventory["expected_con_final_count"] != sum(inventory["declaration_records"].values())
            or inventory["expected_lean4lean_final_count"] != sum(inventory["expected_additions"].values())
            or inventory["expected_nanoda_final_count"] < inventory["expected_con_final_count"]
            or json.loads(log_text(path.parent, run["transcript"])) != report):
        raise ValueError("The Challenge's exact intentional placeholder or declaration inventory differs")
    return report


def verify_repaired_definition_comparison(path, transfer):
    receipt = load(path)
    run, wrapper = receipt["run"], receipt["wrapper"]
    runtime = load(path.parent / "theorem-9-5-native-proof-replay-v1.json")
    pins = runtime["binary_sha256"]
    if (receipt["schema"] != "h1053-v55-repaired-definition-closure-v2" or receipt["assembly_sha256"] != transfer["assembly_sha256"]
            or receipt["exports"] != transfer["exports"] or wrapper["exports"] != transfer["exports"]
            or wrapper["kind"] != "thm" or wrapper["wrapper"]["name"] not in load(ROOT / CONFIG)["theorem_names"]
            or len(wrapper["wrapper"]["levels"]) != 2 or run["exit_code"] != 0
            or run["lean_version"] != runtime["lean_version"]
            or run["lean_sha256"] != pins["lean.exe"] or run["lake_dll_sha256"] != pins["libLake_shared.dll"]
            or run["configuration_sha256"] != sha(ROOT / CONFIG)
            or run["comparison_script_sha256"] != sha(ROOT / "scripts/compare-v55-definition-prefix.lean")):
        raise ValueError("The repaired type and definition comparison inputs differ")
    original = load(path.parent / "theorem-1-2-v55-definition-closure-v1.json")
    old_wrapper = load(path.parent / original["type_comparison"]["log"])
    if (receipt["prefix"] != original["prefix"] or receipt["challenge_closure_sha256"] != original["challenge_closure_sha256"]
            or receipt["unchanged_exact_records"] != original["prefix"]["matched_records"]
            or wrapper["wrapper"] != old_wrapper["wrapper"] or wrapper["declaration_sha256"] != old_wrapper["declaration_sha256"]):
        raise ValueError("The exact final type/dependency comparison is inconsistent with the original checked prefix")
    text = log_text(path.parent, run["transcript"])
    if "PASS: exact V55 transitive definition and theorem-type dependency closure (2 definitions)" not in text.splitlines():
        raise ValueError("The final repaired definition comparison lacks its terminal verdict")
    return receipt


def verify_full_inventory(path, transfer):
    receipt = load(path)
    report, run = receipt["inventory"], receipt["run"]
    command = ["python", "-B", "scripts/count_v55_repaired_export.py", "EXPORTS/solution.ndjson", DOC + SECOND]
    if (receipt["schema"] != "h1053-v55-full-native-inventory-v1" or receipt["assembly_sha256"] != transfer["assembly_sha256"]
            or receipt["repair_receipt_sha256"] != sha(path.parent / SECOND) or report["input"] != transfer["exports"]["solution"]
            or report["assembly_sha256"] != transfer["assembly_sha256"] or run["exit_code"] or run["command"] != command
            or run["script_sha256"] != sha(ROOT / "scripts/count_v55_repaired_export.py")):
        raise ValueError("The complete native declaration inventory does not bind the reconstructed export")
    require_digest(receipt["independent_index_inventory_sha256"])
    counts, additions = report["declaration_records"], report["expected_additions"]
    if (set(counts) != {"axiom", "def", "inductive", "opaque", "quot", "thm"} or set(counts) != set(additions)
            or any(type(value) is not int or value < 0 for value in [*counts.values(), *additions.values()])
            or any(additions[k] > counts[k] for k in counts) or report["expected_con_final_count"] != sum(counts.values())
            or report["expected_lean4lean_final_count"] != sum(additions.values())
            or report["expected_nanoda_final_count"] < report["expected_con_final_count"]
            or json.loads(log_text(path.parent, run["transcript"])) != report):
        raise ValueError("The complete native declaration counts or their replay transcript differ")
    return report


def verify_repaired_full_mode(path, mode, transfer):
    receipt = load(path)
    directory = path.parent.parent
    inventory_path = directory / "theorem-1-2-v55-full-native-inventory-v1.json"
    inventory = verify_full_inventory(inventory_path, transfer)
    run = receipt["run"]
    workers = run["workers"]
    attempt = run.get("attempt", 1)
    if (receipt["schema"] != "h1053-v55-repaired-full-kernel-mode-v1" or receipt["mode"] != mode
            or receipt["assembly_sha256"] != transfer["assembly_sha256"] or receipt["exports"] != transfer["exports"]
            or receipt["inventory_sha256"] != sha(inventory_path) or run["exports_before"] != transfer["exports"]
            or run["exports_after"] != transfer["exports"] or run["proof_binding"] not in {"windows_read_share_and_sha256", "sha256_before_and_after"}
            or run["mode"] != mode or run["status"] != "accepted" or run["exit_code"] != 0
            or type(workers) is not int or not 1 <= workers <= 10 or type(attempt) is not int or attempt < 1):
        raise ValueError("A full native replay does not bind the exact complete Solution and terminal verdict")
    if mode in {"con-ron", "con-leche"}:
        runtime = load(directory / "two-late-newer-kernels-v1.json")
        exe = mode + ".exe"
        digest, version = runtime["checker_sha256"][exe], runtime["checker_distribution"]
        arguments = ["--verified", f"--jobs={workers}", "--progress=10s", "EXPORTS/solution.ndjson"]
    elif mode == "nanoda":
        runtime = load(directory / "theorem-1-2-nanoda-stack-pin-v1.json")
        exe = "nanoda_bin.exe"
        digest, version = runtime["checker_sha256"][exe], runtime["checker_distribution"]
        arguments = ["OUTPUT/nanoda.json"]
        configuration = receipt["configuration"]
        expected = {"use_stdin": False, "export_file_path": "EXPORTS/solution.ndjson", "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
                    "unpermitted_axiom_hard_error": True, "num_threads": workers, "stack_size_bytes": runtime["stack_size_bytes"],
                    "nat_extension": True, "string_extension": True, "print_success_message": True, "pp_to_stdout": True}
        if configuration != expected:
            raise ValueError("The complete NanoDa configuration differs from the exact repaired export policy")
        require_digest(run["configuration_sha256"])
    else:
        runtime = load(directory / PIN)
        exe = {"lean-default": "leanchecker.exe", "lean-paranoid": "leanchecker-paranoid.exe", "lean4lean": "lean4lean.exe"}[mode]
        digest, version = runtime["binary_sha256"][exe], runtime["lean_version"]
        arguments = (["--verbose", "--import"] if mode == "lean4lean" else ["--from-export"]) + ["EXPORTS/solution.ndjson"]
    if (run["checker_sha256"] != digest or run["checker_distribution"] != version
            or run["checker_pin_sha256"] != sha(directory / PIN)
            or run["command"] != [f"CHECKER_BIN/{exe}", *arguments]):
        raise ValueError("The complete native replay did not use the pinned checker and command")
    allocator = run.get("allocator_environment", {})
    if allocator:
        allowed = {"MIMALLOC_PURGE_DELAY": "0", "MIMALLOC_PURGE_DECOMMITS": "1", "MIMALLOC_ARENA_EAGER_COMMIT": "0"}
        if mode not in {"con-ron", "con-leche"} or allocator != allowed:
            raise ValueError("The recorded complete replay allocator environment differs")
        require_digest(run["allocator_options_sha256"])
        options = log_text(directory, run["allocator_transcript"])
        for name, value in allocator.items():
            option = name.removeprefix("MIMALLOC_").lower()
            if not re.search(rf"(?m)^\s*option '{option}': {value}\s*$", options):
                raise ValueError("The pinned checker did not attest its recorded allocator environment")
    libraries = run["dynamic_library_sha256"]
    require_digest(run["lean_binary_sha256"])
    if not libraries or any(not name.endswith(".dll") for name in libraries):
        raise ValueError("The complete replay has no valid dynamic library inventory")
    for value in libraries.values():
        require_digest(value)
    if mode in {"con-ron", "con-leche", "nanoda"}:
        if libraries != load(directory / "two-late-newer-kernels-v1.json")["dynamic_library_sha256"]:
            raise ValueError("The independent checker runtime libraries differ from the pinned newer distribution")
    else:
        baseline = load(directory / "theorem-9-5-native-proof-replay-v1.json")["binary_sha256"]
        if run["lean_binary_sha256"] != baseline["lean.exe"] or libraries.get("libLake_shared.dll") != baseline["libLake_shared.dll"]:
            raise ValueError("The stock checker runtime differs from its pinned distribution")
    require_digest(receipt["local_terminal_sha256"])
    require_digest(receipt["controller_status_sha256"])
    require_digest(run["original_transcript_sha256"])
    expected_counts = {key: inventory[key] for key in ("expected_lean4lean_final_count", "expected_nanoda_final_count", "expected_con_final_count")}
    if run["expected_counts"] != expected_counts:
        raise ValueError("The complete native replay declaration inventory differs")
    text = log_text(directory, run["transcript"])
    if re.search(r"[A-Za-z]:[\\/]", text):
        raise ValueError("The portable native transcript contains an absolute Windows path")
    if mode in {"con-ron", "con-leche"}:
        accepted = re.findall(rf"(?m)^{mode}: accepted ([1-9]\d*) declarations \(--verified\)\s*$", text) == [str(inventory["expected_con_final_count"])]
    elif mode == "lean4lean":
        accepted = re.findall(r"(?m)^checked ([1-9]\d*) declarations\s*$", text) == [str(inventory["expected_lean4lean_final_count"])]
    elif mode == "nanoda":
        accepted = re.findall(r"(?m)^Checked ([1-9]\d*) declarations with no (?:errors|typechecker errors(?:, \d+ pretty printer errors:.*)?)\s*$", text) == [str(inventory["expected_nanoda_final_count"])]
    else:
        accepted = text.splitlines().count("Lean default kernel accepts the solution") == 1
    if not accepted:
        raise ValueError("The full replay lacks its exact native terminal acceptance marker")
    usage = run["resource_usage"]
    controller = receipt["controller"]
    require_digest(controller["original_transcript_sha256"])
    if (run["elapsed_seconds"] <= 0 or not 0 < run["job_cpu_rate"] <= 10000
            or not 0 < usage["peak_private_commit_bytes"] <= run["job_memory_cap_mib"] * 2**20
            or controller["exit_code"] != 0 or controller["working_set_ceiling_reached"]
            or controller["cpu_percent_limit"] != run["job_cpu_rate"] / 100
            or controller["committed_memory_limit_bytes"] != run["job_memory_cap_mib"] * 2**20):
        raise ValueError("The complete native run did not terminate within its recorded resource limits")
    controller_text = log_text(directory, controller["transcript"])
    start = f"Starting {mode} on the complete Solution SHA-256 {transfer['exports']['solution']['sha256']}, {workers} worker(s)."
    finish = f"Full {mode}: accepted; exit 0; elapsed {run['elapsed_seconds']:.1f} seconds"
    lines = controller_text.splitlines()
    if (re.search(r"[A-Za-z]:[\\/]", controller_text) or lines.count(start) != 1 or lines.count(finish) != 1
            or lines.index(start) >= lines.index(finish)):
        raise ValueError("The portable controller transcript lacks the ordered exact start and acceptance markers")


def linux_runtime_hashes(text):
    result = {}
    for binary in ("lean", "lake", "bwrap"):
        hashes = re.findall(rf"(?m)^([a-f0-9]{{64}})  /work/[A-Za-z0-9./-]+/{binary}\s*$", text)
        if len(hashes) != 1:
            raise ValueError(f"The Linux transcript lacks a unique exact {binary} binary digest")
        result[binary] = hashes[0]
    return result


def verify_linux_preflight(path, transfer):
    receipt = load(path)
    preflight, runtime = receipt["preflight"], receipt["runtime"]
    known = load(path.parent / "sandboxed-comparator/h1053-corollary-6-7-proof-exports/input.json")["runtime"]
    if (receipt["schema"] != "h1053-v55-repaired-linux-preflight-v1" or receipt["assembly_sha256"] != transfer["assembly_sha256"]
            or receipt["exports"] != transfer["exports"] or receipt["configuration_sha256"] != sha(ROOT / CONFIG)
            or preflight["exit_code"] or preflight["accelerator"] != "whpx" or receipt["proof_binding"] != "windows_read_share_and_sha256"
            or runtime["lean_version"] != known["lean_version"] or runtime["binary_sha256"]["lean"] != known["lean_sha256"]
            or runtime["binary_sha256"]["lake"] != known["lake_sha256"] or runtime["bubblewrap_version"] != "bubblewrap 0.8.0"
            or runtime["binary_sha256"]["bwrap"] != "85580dd52ed366ece8844e90fa75ac7c4de8802963071344e123221fb9f6f11e"):
        raise ValueError("The repaired Linux preflight differs from the exact complete export/runtime")
    for value in (receipt["local_preflight_receipt_sha256"], preflight["intake_seed_sha256"], preflight["replay_seed_sha256"],
                  runtime["lean_archive_sha256"], runtime["bubblewrap_package_sha256"]):
        require_digest(value)
    text = log_text(path.parent, preflight["transcript"])
    if (re.findall(r"(?m)^H1053_V55_COMPARATOR_PREFLIGHT_EXIT=(\d+)\s*$", text) != ["0"]
            or linux_runtime_hashes(text) != runtime["binary_sha256"] or runtime["lean_version"] not in text
            or runtime["bubblewrap_version"] not in text
            or f"PASS: full on-disk challenge SHA-256 {transfer['exports']['challenge']['sha256']}" not in text
            or f"PASS: repaired read-only intake SHA-256 {transfer['exports']['solution']['sha256']}" not in text
            or "Ready for Lake Comparator on the retained exact exports." not in text):
        raise ValueError("The complete Linux guest preflight did not attest the exact retained pair")
    return receipt


def verify_stock_monitor(path, monitor, expected_seed, transfer):
    monitor_path = path.parent / "theorem-1-2-v55-stock-monitor-preflight-v1.json"
    monitor_record = load(monitor_path)
    if (monitor["preflight_sha256"] != sha(monitor_path)
            or {key: value for key, value in monitor.items() if key not in ("preflight_sha256", "smoke_transcript")} != monitor_record
            or monitor_record["schema"] != "h1053-stock-comparator-monitor-v1"
            or monitor_record["assembly_sha256"] != transfer["assembly_sha256"]
            or monitor_record["original_seed_sha256"] != expected_seed
            or monitor_record["monitor_script_sha256"] != sha(ROOT / "scripts/monitor-stock-lean-linux.sh")
            or monitor_record["probe_offsets"] != {"replay": "0x992ec50", "kernel": "0x9a34740"}
            or monitor_record["checker_sha256"] != "2b2ff08805ace61c935b023f8114ac3f7f1d3bc79cb4e8c47ef7801a5af58798"
            or monitor_record["library_sha256"] != "e2c403b411497bbc325d0a26bf57ba0132271750bf6d84e32cd61a9db4777252"):
        raise ValueError("The monitored Comparator seed or unchanged checker binding differs")
    for key in ("monitored_seed_sha256", "original_preflight_sha256", "monitored_preflight_sha256", "counter_smoke_sha256"):
        require_digest(monitor_record[key])
    inventory = load(path.parent / "theorem-1-2-v55-full-native-inventory-v1.json")["inventory"]
    if monitor_record["expected_additions"] != sum(inventory["expected_additions"].values()):
        raise ValueError("The monitored kernel addition denominator differs from the exact export")
    smoke = log_text(path.parent, monitor["smoke_transcript"])
    if (any(smoke.splitlines().count(marker) != 1 for marker in
            ("GOOD EXACT COUNTERS PASS", "NEGATIVE TEST REJECTED", "COUNTER SMOKE PASS", "H1053_STOCK_TRACE_SMOKE_EXIT=0"))
            or any(not re.search(rf"(?m)^\s*{re.escape('/work/lean-4.36.0-linux/lib/lean/libleanshared.so')} {event}\s+{counter}\s*$", smoke)
                   for event in ("replay_enter", "replay_return", "kernel_return") for counter in (2400, 2401))):
        raise ValueError("The unchanged stock monitor lacks its exact positive and negative controls")
    return monitor_record["monitored_seed_sha256"]


def verify_repaired_linux_comparator(path, transfer):
    receipt = load(path)
    preparation_path = path.parent / "theorem-1-2-v55-repaired-linux-preflight-v1.json"
    preparation = verify_linux_preflight(preparation_path, transfer)
    run = receipt["run"]
    runtime = preparation["runtime"]
    monitor = run.get("progress_monitor")
    expected_seed = preparation["preflight"]["replay_seed_sha256"]
    if monitor is not None:
        expected_seed = verify_stock_monitor(path, monitor, expected_seed, transfer)
    if (receipt["schema"] != "h1053-v55-repaired-linux-comparator-v1" or receipt["assembly_sha256"] != transfer["assembly_sha256"]
            or receipt["exports"] != transfer["exports"] or receipt["preflight_receipt_sha256"] != sha(preparation_path)
            or receipt["configuration_sha256"] != sha(ROOT / CONFIG) or run["status"] != "accepted"
            or run["qemu_exit"] != 0 or run["guest_exit"] != 0 or run["accelerator"] != "whpx"
            or run["replay_seed_sha256"] != expected_seed
            or run["runtime_sha256"] != runtime["binary_sha256"]):
        raise ValueError("The full sandboxed Comparator verdict differs from the exact prepared export/runtime")
    command = ["lake", "comparator", "--config", CONFIG, "--challenge-from-export", "EXPORTS/challenge.ndjson",
               "--solution-from-export", "EXPORTS/solution.ndjson"]
    if run["reader_command"] != command:
        raise ValueError("The stock Comparator replay command differs")
    require_digest(receipt["local_terminal_sha256"])
    require_digest(receipt["controller_status_sha256"])
    text = log_text(path.parent, run["transcript"])
    markers = ["mixed-b9.json: OK", runtime["lean_version"],
               *[f"PASS: full on-disk {kind} SHA-256 {row['sha256']}" for kind, row in transfer["exports"].items()],
               "Running Lean default kernel on solution", "Lean default kernel accepts the solution",
               "Your solution is okay!", "H1053_V55_COMPARATOR_REPLAY_EXIT=0"]
    lines = [line.removeprefix("h1053-v55 login: ") for line in text.splitlines()]
    if (any(lines.count(marker) != 1 for marker in markers) or [lines.index(marker) for marker in markers] != sorted(lines.index(marker) for marker in markers)
            or linux_runtime_hashes(text) != runtime["binary_sha256"]):
        raise ValueError("The full Linux Comparator transcript lacks the ordered exact proof and acceptance markers")
    if monitor is not None:
        count = monitor["expected_additions"]
        final = rf"(?m)^H1053_KERNEL_PROGRESS_FINAL entered={count} completed={count} kernel_returns={count} expected={count} elapsed_s=\d+ checker_pid=\w+\s*$"
        if (len(re.findall(final, text)) != 1 or lines.count("H1053_STOCK_TRACE_READY") != 1
                or lines.count("H1053_KERNEL_MONITOR_EXIT=0") != 1
                or lines.index("H1053_STOCK_TRACE_READY") >= lines.index("Running Lean default kernel on solution")
                or lines.index("H1053_KERNEL_MONITOR_EXIT=0") >= lines.index("H1053_V55_COMPARATOR_REPLAY_EXIT=0")):
            raise ValueError("The full Comparator lacks its exact stock kernel observation")
    control = receipt["controller"]
    if control["exit_code"] != 0 or control["working_set_ceiling_reached"] or control["committed_memory_limit_bytes"] <= run["guest_memory_mib"] * 2**20:
        raise ValueError("The full Linux Comparator host resource record differs")
    log_text(path.parent, control["transcript"])
