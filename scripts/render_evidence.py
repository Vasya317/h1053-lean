"""Render the H1053 verification matrix from the published index and receipts."""

import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

from check_v55_native_receipt import (
    valid_memory_cap, verify_v55_comparison_attempt, verify_v55_definition_prefix, verify_v55_exports,
    verify_v55_kernel_mode, verify_v55_native,
    verify_v55_solution_axioms,
)
from check_v55_repaired_exports import (
    verify_v55_repaired_exports, verify_portable_reproduction,
    verify_repaired_axioms, verify_challenge_boundary, verify_repaired_definition_comparison, verify_full_inventory, verify_repaired_full_mode,
    verify_linux_preflight, verify_repaired_linux_comparator,
)
from check_v55_leck_receipt import verify_receipt as verify_leck_receipt
from replay_comparator import commit_from_version
from replay_comparator_batch import (
    ARCHIVE_NAME, HEX, REPLAY, RUNTIME_INPUTS, V55_CONFIG, has_exact_native_kernels, kernel_mode, replay_arguments,
    terminal_status,
)
from verify import AXIOMS, ROOT, TRACE, sha, unique_roots


ARITHMETIC = {
    "Theorem 1.1": ("specialization", "Integer minors for the five-variable squarefree multiplication maps"),
    "Theorem 1.2": ("certificate", "All 274 rank transcripts replayed and bound to 402 archived obligations across 387 lists"),
    "Example 1.3": ("calculation", "Two explicit cubics and the repeated-cubic case"),
    "Proposition 6.2": ("calculation", "All 358 bounded-profile dimension margins"),
    "Theorem 6.3": ("specialization", "Integer minors for the width-four maximal-rank specialization"),
    "Corollary 6.7": ("hypotheses", "Strict variable bound and positive truncation"),
    "Theorem 9.2": ("specialization", "Prime comparison ideal, late cubic ranks and quotient coefficients"),
    "Theorem 9.4": ("specialization", "Hessian determinant 2 for product avoidance and the late cubic ranks"),
    "Theorem 9.5": ("specialization", "Integer minors for the specialization with a nonreduced early equation"),
    "Theorem 9.6": ("specialization", "Dimension premises and integer minors for offsets 5 and 3"),
    "Theorem 9.7": ("specialization", "Two-step profile, rank-152 sparse minor and degree-83 dimension 3721"),
    "Theorem 9.8": ("specialization", "Three-step profile, rank-2002 sparse minor and degree-151 dimension 51125"),
    "Theorem 9.9": ("specialization", "Regular window, rank-65 sparse minor and degree-50 dimension 648"),
    "Theorem 9.10": ("specialization", "Explicit grid interpolation gives multiplication ranks 16 and 17 in degree 82"),
    "Theorem 9.11": ("specialization", "Two unit triangular minors verify ranks 7084 and 8239 in degree 150"),
    "Corollary 9.12": ("specialization", "Equal full Hilbert functions and certified degree-150 ranks on two graded-isomorphic bases"),
}
CHECKS = (
    ("mathematical_correspondence", "Paper"),
    ("artifact_integrity", "Bytes"),
    ("archived_lean_evidence", "Archive"),
    ("source_build", "Build"),
    ("lean_import", "Import"),
    ("downstream_application", "Application"),
    ("arithmetic_certificate", "Arithmetic"),
    ("challenge_independence", "Challenge"),
    ("statement_comparison", "Type comparison"),
    ("definition_dependency_comparison", "Definition closure"),
    ("negative_control", "Negative control"),
    ("comparator", "Comparator"),
    ("proof_export", "Proof export"),
    ("kernel_replay", "Kernel replay"),
)
KERNEL_LABELS = {
    "lean-default": "Lean default",
    "lean-paranoid": "Lean paranoid",
    "lean4lean": "lean4lean",
    "nanoda": "NanoDa",
    "con-ron": "con-ron",
    "con-leche": "con-leche",
}
PENDING_COMPARISON_CHECKS = {"definition_dependency_comparison", "comparator", "kernel_replay"}
STATE = {
    "documented": "Guide",
    "verified_bytes": "Pinned",
    "archived": "Recorded",
    "compact_rebuild": "Compact",
    "compact_retained_boundary": "Compact with retained boundary",
    "fresh_compact_build": "Fresh compact source build",
    "targeted_build": "Targeted",
    "checked": "Checked",
    "retained_objects": "Retained objects",
    "local_consumer": "Local consumer",
    "compact_application": "Compact application",
    "git_consumer": "Git consumer",
    "archive_application": "Archive application",
    "lean_type_check": "Local type check",
    "specialization": "Specialization",
    "certificate": "Certificate",
    "calculation": "Calculation",
    "hypotheses": "Hypotheses",
    "conditional": "Conditional",
    "independent_challenge": "Independent source and export",
    "hosted_exports": "Hosted exports",
    "sandboxed_comparator": "Sandboxed Comparator",
    "independent_pair_comparison": "Exact pair comparison + Leck",
    "native_comparison": "Native export match",
    "native_comparison_resource_limit": "Memory limit reached",
    "exported_wrapper_match": "Exact exported wrapper type",
    "definition_closure": "Checked definitions",
    "native_kernel_replay": "Six native checks",
    "native_kernel_partial": "Partial native replay",
    "native_kernel_two_versions": "Six checks (two versions)",
    "sandboxed_default_kernel": "Lean default (sandboxed)",
    "independent_leck_kernel": "Leck independent replay",
    "paired_exports": "Paired exports",
    "challenge_export_only": "Challenge only",
    "pending": "Pending",
    "unlisted": "Unlisted",
}


def check(state, evidence=None, scope=None):
    row = {"state": state}
    if evidence is not None:
        row["evidence"] = evidence
    if scope is not None:
        row["scope"] = scope
    return row


def retained_compact_roots(docs, path, index, roots, compact_sources, independent_path, pending, boundary):
    receipt = json.loads((docs / path).read_bytes())
    folder = (docs / path).parent
    require_successful_evidence(receipt["run"], folder, {})
    dependent = receipt["dependent_source_builds"]
    retained = receipt["retained_boundary"]
    anchor_path = folder / "theorem-9-5-native-proof-replay-v1.json"
    anchor = json.loads(anchor_path.read_bytes())["verified_closure"]
    object_name = boundary.removesuffix(".lean")
    expected_members = {object_name + suffix for suffix in (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")}
    if (receipt["schema"] != "h1053-compact-retained-boundary-v1"
            or receipt["toolchain"] != (ROOT / "lean-toolchain").read_text().strip()
            or receipt["source_modules"] != len(compact_sources) or receipt["fresh_source_modules"] != len(compact_sources) - 1
            or receipt["independent_build_sha256"] != sha(docs / independent_path)
            or dependent.keys() != pending - {boundary}
            or retained["source"] != boundary or retained["source_sha256"] != compact_sources[boundary]
            or retained["anchor_sha256"] != sha(anchor_path) or retained["archive_stage"] != anchor["stage"]
            or retained["manifest_sha256"] != anchor["terminal_manifest_sha256"]
            or retained["members"].keys() != expected_members):
        raise ValueError("Invalid compact build with one retained boundary")
    caps = {"compact-retained-boundary-v1": 12288, "compact-retained-seven-isolated-v1": 24576,
            "compact-retained-boundary-v2": 12288}
    runs = receipt["scoped_runs"]
    failed = "compact-retained-boundary-v1"
    if (runs.keys() != caps.keys() or any(run["cpu_cap_percent"] != 50 or run["memory_cap_mib"] != caps[name]
           or run["peak_commit_mib"] <= 0 for name, run in runs.items())
            or runs[failed]["scope"] != "partial before allocation failure"
            or any(run["scope"] != "successful" or run["peak_commit_mib"] > caps[name]
                   for name, run in runs.items() if name != failed)):
        raise ValueError("Invalid resource limits for the compact continuation")
    for source, row in dependent.items():
        command = ["-j", "1", "--trust=0", "-o", "<scratch-lib>/" + source.replace(".lean", ".olean"), source]
        if (row["source"] != source or row["source_sha256"] != compact_sources[source]
                or row["exit_code"] != 0 or row["run"] not in runs or row["arguments"] != command):
            raise ValueError(f"Invalid compact source build record: {source}")
    named = receipt["named_roots"]
    probe = folder / "probes/CompactProofRoots.lean"
    root_log = folder / "logs/compact-retained-root-check-v1.log"
    expected_roots = {name for name, entry in roots.items() if entry["file"] in compact_sources}
    checks = [line.removeprefix("#print axioms ") for line in probe.read_text().splitlines() if line.startswith("#print axioms ")]
    matches = TRACE.findall(root_log.read_text())
    axioms = {name: sorted(item.strip() for item in raw.split(",") if item.strip()) for name, raw in matches}
    if (len(expected_roots) != 8 or len(checks) != 8 or set(checks) != expected_roots or len(matches) != 8
            or axioms.keys() != expected_roots or axioms != named["observed_axioms"]
            or any(set(row) - AXIOMS for row in axioms.values()) or named["exit_code"] != 0
            or named["index_sha256"] != sha(index) or named["check_sha256"] != sha(probe)
            or named["log_sha256"] != sha(root_log)):
        raise ValueError("The compact continuation has no exact eight-root verdict")
    return expected_roots


def fresh_compact_roots(docs, path, index, roots, sources, independent_path, pending, boundary):
    folder = (docs / path).parent
    receipt = json.loads((docs / path).read_bytes())
    independent = json.loads((docs / independent_path).read_bytes())
    run = receipt["run"]
    require_successful_evidence(run, folder, {})
    log = (folder / run["log"]).read_text(encoding="utf-8-sig")
    before_resources, boundary_resources, dependent_resources = re.split(
        r"(?m)^(?:Boundary|Dependent) resource record$", log, maxsplit=2)
    current_resources = dependent_resources.lstrip("\n").split("\n\n", 1)[0]
    fresh_boundary, records = receipt["fresh_boundary"], receipt["dependent_source_builds"]
    object_name = boundary.removesuffix(".lean") + ".olean"
    suffixes = {".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig"}
    pins = json.loads((folder / "theorem-9-5-native-proof-replay-v1.json").read_bytes())
    def valid_resources(usage, trace):
        return (usage["cpu_cap_percent"] == 50 and not usage["working_set_ceiling_reached"]
                and 0 < max(usage["peak_commit_mib"], usage["peak_working_set_mib"]) <= usage["memory_cap_mib"]
                and usage["adaptive_memory"]["limit_percent"] == 70 and valid_memory_cap(usage, trace))

    if (receipt["schema"] != "h1053-compact-fresh-source-build-v1" or receipt["toolchain"] != independent["toolchain"]
            or receipt["source_modules"] != len(sources) or receipt["independent_source_modules"] != independent["built_modules"]
            or receipt["independent_build_sha256"] != sha(docs / independent_path) or records.keys() != pending - {boundary}
            or fresh_boundary["source"] != boundary or fresh_boundary["source_sha256"] != sources[boundary]
            or fresh_boundary["members"].keys() != {boundary.removesuffix(".lean") + suffix for suffix in suffixes}
            or fresh_boundary["inputs_sha256"] != independent["run"]["inputs_sha256"]
            or fresh_boundary["lean_sha256"] != pins["binary_sha256"]["lean.exe"]
            or fresh_boundary["lean_version"] != pins["lean_version"]
            or not valid_resources(fresh_boundary["resource_usage"], boundary_resources)
            or not valid_resources(run["resource_usage"], current_resources)
            or f"Independent source build receipt: {receipt['independent_build_sha256']}" not in before_resources.splitlines()
            or f"Fresh boundary transcript SHA-256: {fresh_boundary['log_sha256']}" not in before_resources.splitlines()
            or f"Dependent build transcript SHA-256: {run['original_log_sha256']}" not in before_resources.splitlines()
            or f"Exact module SHA-256: {sources[boundary]}" not in boundary_resources.splitlines()
            or (f"PASS: synchronous Lean build of {boundary}; object SHA-256 "
                f"{fresh_boundary['members'][object_name]}") not in boundary_resources.splitlines()
            or "PASS: 209 fresh compact sources and eight exact roots." not in dependent_resources.splitlines()):
        raise ValueError("Invalid fresh compact source build")
    built = {**independent["olean_sha256"], boundary: fresh_boundary["members"][object_name],
             **{source: row["object_sha256"] for source, row in records.items()}}
    lines = set(dependent_resources.splitlines())
    attempts = {run["original_log_sha256"]}
    for attempt in run["earlier_attempts"]:
        digest, memory = attempt["sha256"], attempt["adaptive_memory"]
        total, available, commit = (memory[key] for key in (
            "total_physical_bytes", "available_physical_bytes", "available_commit_bytes"))
        reserve = 4096 * 2**20
        caps = min(total * 70 // 100, available - reserve, commit - reserve) // 2**20
        markers = (f"Earlier dependent run SHA-256: {digest}\n"
                   f"H1053 adaptive memory: {json.dumps(memory, sort_keys=True)}\n"
                   f"Windows hard caps active: CPU 50%, committed job memory {caps} MiB")
        if (digest in attempts or memory["limit_percent"] != 70 or memory["reserve_mib"] != 4096
                or not 0 <= available <= total or commit < 0 or attempt["cpu_cap_percent"] != 50
                or not 0 < caps == attempt["memory_cap_mib"] or markers not in dependent_resources):
            raise ValueError("Invalid earlier capped dependent build")
        attempts.add(digest)
    project_import = re.compile(r"^\s*(?:public |private |meta )*import (?:all )?(PublicationFormalization\.[\w'.]+)\s*$", re.M)
    for source, row in records.items():
        text = (ROOT / source).read_text(encoding="utf-8-sig")
        imports = {name.replace(".", "/") + ".lean" for name in project_import.findall(text)}
        output = "<fresh-library>/" + source.removesuffix(".lean") + ".olean"
        command = ["-j", "1", "--trust=0", "-DwarningAsError=true", "-o", output, source]
        markers = ("$ lean " + " ".join(command) + f"\nPASS: {source}; object SHA-256 {built[source]}\n"
                   f"Build attempt SHA-256: {row['attempt_log_sha256']}")
        if (row["source"] != source or row["source_sha256"] != sources[source] or row["exit_code"] != 0
                or row["arguments"] != command or row["direct_import_sha256"] != {name: built[name] for name in imports}
                or row["object_members"].keys() != suffixes or row["object_members"][".olean"] != row["object_sha256"]
                or row["boundary_receipt_sha256"] != fresh_boundary["receipt_sha256"]
                or row["attempt_log_sha256"] not in attempts or markers not in dependent_resources):
            raise ValueError(f"Invalid source build record on the fresh boundary: {source}")
    named = receipt["named_roots"]
    root_log = (folder / named["log"]).resolve(strict=True)
    if root_log.parent != (folder / "logs").resolve(strict=True):
        raise ValueError("The fresh compact build root log lies outside the evidence directory")
    probe = folder / "probes/CompactProofRoots.lean"
    expected = {name for name, row in roots.items() if row["file"] in sources}
    checks = re.findall(r"(?m)^#print axioms (.+)$", probe.read_text(encoding="utf-8-sig"))
    matches = TRACE.findall(root_log.read_text(encoding="utf-8-sig"))
    axioms = {name: sorted(item.strip() for item in raw.split(",") if item.strip()) for name, raw in matches}
    if (len(expected) != 8 or len(checks) != 8 or set(checks) != expected or len(matches) != 8 or axioms.keys() != expected
            or axioms != named["observed_axioms"] or any(set(row) - AXIOMS for row in axioms.values()) or named["exit_code"] != 0
            or named["index_sha256"] != sha(index) or named["check_sha256"] != sha(probe)
            or named["log_sha256"] != sha(root_log) or "$ " + " ".join(named["command"]) not in lines):
        raise ValueError("The fresh compact build has no exact eight-root verdict")
    return expected


def validate_boundary_split(docs, path, retained_path, boundary):
    receipt = json.loads((docs / path).read_bytes())
    retained = json.loads((docs / retained_path).read_bytes())["retained_boundary"]
    run = receipt["run"]
    folder = (docs / path).parent
    require_successful_evidence(run, folder)
    transcript = (folder / run["log"]).read_text()
    rows = TRACE.findall(transcript)
    reports = {name: sorted(a.strip() for a in raw.split(",") if a.strip()) for name, raw in rows}
    objects, = [json.loads(line) for line in transcript.splitlines() if line.startswith("{")]
    if (receipt["schema"] != "h1053-compact-boundary-split-v1" or receipt["module"] != boundary
            or receipt["archived_source_sha256"] != retained["source_sha256"]
            or receipt["retained_manifest_sha256"] != retained["manifest_sha256"]
            or receipt["fresh_original_sources_added"] != 0 or receipt["row_count"] != 18
            or receipt["limits"] != {"commit_mib": 8192, "cpu_percent": 50}
            or not 0 < receipt["peak_job_commit_mib"] <= receipt["limits"]["commit_mib"]
            or f"Derived split source SHA-256: {receipt['derived_source_sha256']}" not in transcript
            or f"Windows job memory peak counter: {receipt['peak_job_commit_mib']} MiB" not in transcript
            or len(rows) != len(reports) or len(reports) != 3 or reports != receipt["observed_axioms"]
            or any(set(row) - AXIOMS or f"PASS: exact archived type for {name}" not in transcript
                   for name, row in reports.items())
            or objects != receipt["derived_objects_sha256"]
            or "PASS: 18 boundary rows, two theorem types and one definition body" not in transcript):
        raise ValueError("Invalid split boundary evidence")


def catalogue():
    docs = ROOT / "docs"
    index = docs / "numbered-results.json"
    roots = unique_roots(index)
    rows = json.loads(index.read_bytes())["results"]
    navigation_path = docs / "numbered-results-navigation.json"
    navigation = json.loads(navigation_path.read_bytes())
    editorial_rows = navigation["results"]
    if ([{key: value for key, value in row.items() if key != "editorial_location"}
         for row in editorial_rows] != rows
            or navigation["published_index_sha256"].lower() != sha(index)):
        raise ValueError("The editorial locations differ from the original result index")
    archive_path = "verification/published-archive-scope-v1.json"
    archive = json.loads((docs / archive_path).read_bytes())
    release = json.loads((ROOT / "release.json").read_bytes())
    if (
        archive["numbered_index_sha256"] != sha(index)
        or archive["lean_archive"]["sha256"] != release["lean_sha256"]
        or archive["lean_archive"]["mapped_declarations_in_checked_roots"] != len(roots)
        or archive["numbered_results"] != len(rows)
    ):
        raise ValueError("The archived evidence scope differs from the published result index")
    compact_path = "verification/compact-clean-rebuild-v1.json"
    compact = json.loads((docs / compact_path).read_bytes())
    built = set(compact["accepted_declarations"])
    if not built <= roots.keys() or compact["build"]["exit_code"] != 0:
        raise ValueError("Invalid compact-build receipt")
    expanded_attempts_path = "verification/compact-expanded-attempts-v1.json"
    expanded_attempts = json.loads((docs / expanded_attempts_path).read_bytes())
    if (expanded_attempts["schema"] != "h1053-compact-expanded-attempts-v1"
            or expanded_attempts["scope"]["clean_build_verdict"] != "incomplete"
            or sha(docs / "verification" / expanded_attempts["log"]) != expanded_attempts["sha256"]
            or any(sha(ROOT / path) != digest for path, digest in expanded_attempts["inputs_sha256"].items())):
        raise ValueError("Invalid expanded compact build attempt evidence")
    compact_boundary_path = "verification/compact-boundary-synchronous-v1.json"
    compact_boundary = json.loads((docs / compact_boundary_path).read_bytes())
    require_evidence(compact_boundary["run"], docs / "verification", None, 1)
    compact_sources = json.loads((docs / "compact-sources.json").read_bytes())["files"]
    if (compact_boundary["schema"] != "h1053-compact-boundary-synchronous-v1"
            or compact_boundary["source_sha256"] != compact_sources[compact_boundary["module"]]
            or compact_boundary["outcome"] != "allocation_failure"
            or compact_boundary["produced_target_object"]):
        raise ValueError("Invalid synchronous boundary build evidence")
    allocator_path = "verification/compact-boundary-allocator-v1.json"
    allocator = json.loads((docs / allocator_path).read_bytes())
    require_evidence(allocator["run"], docs / "verification", None, 1)
    if (allocator["schema"] != "h1053-compact-boundary-allocator-attempt-v1"
            or allocator["module"] != compact_boundary["module"]
            or allocator["source_sha256"] != compact_boundary["source_sha256"]
            or allocator["limits"] != {"commit_mib": 24576, "cpu_percent": 50}
            or allocator["allocator"]["options"] != {"arena_eager_commit": 0, "purge_decommits": 1, "purge_delay": 0}
            or allocator["outcome"] != "allocation_failure" or allocator["compiler_exit_code"] != 3221226505
            or allocator["produced_target_object"]):
        raise ValueError("Invalid boundary allocator control evidence")
    historical_boundary_path = "verification/historical-boundary-source-replay-v1.json"
    boundary_replay = json.loads((docs / historical_boundary_path).read_bytes())
    boundary_imports = boundary_replay["project_import_checkpoints"]
    boundary_source = boundary_replay["source"]
    if (boundary_replay["schema"] != "h1053-historical-boundary-source-replay-v1"
            or boundary_source != compact_boundary["module"] or boundary_source in boundary_imports
            or len(boundary_imports) != 10
            or boundary_replay["archive_doi"] != archive["paper_doi"]
            or boundary_replay["archive_sha256"] != archive["lean_archive"]["sha256"]
            or boundary_replay["archive_manifest_sha256"] != archive["lean_archive"]["manifest_sha256"]
            or boundary_replay["recorded_library_revisions"]["mathlib"] != archive["mathlib_revision"]):
        raise ValueError("The historical boundary source replay differs from the published archive")
    for path, entry in {boundary_source: boundary_replay["checkpoint"], **boundary_imports}.items():
        source_record = entry["result"]
        if (source_record["source"] != path or source_record["source_sha256"].lower() != compact_sources[path]
                or source_record["olean_sha256"] != entry["output_sha256"][path.removesuffix(".lean") + ".olean"]):
            raise ValueError(f"Invalid historical source replay binding: {path}")
    independent_path = "verification/compact-independent-build-v1.json"
    independent = json.loads((docs / independent_path).read_bytes())
    require_successful_evidence(independent["run"], docs / "verification")
    rebuilt = independent["source_sha256"]
    pending = {module.replace(".", "/") + ".lean" for module in independent["pending_modules"]}
    if (independent["schema"] != "h1053-compact-independent-build-v1"
            or independent["source_modules"] != len(compact_sources)
            or independent["built_modules"] != len(rebuilt) or len(rebuilt) != 167
            or set(rebuilt) != set(independent["olean_sha256"])
            or pending != compact_sources.keys() - rebuilt.keys() or boundary_source not in pending
            or independent["named_roots_rechecked"]
            or any(compact_sources[path] != digest for path, digest in rebuilt.items())):
        raise ValueError("Invalid independent compact source coverage")
    retained_compact_path = "verification/compact-retained-boundary-v1.json"
    expanded_roots = retained_compact_roots(docs, retained_compact_path, index, roots, compact_sources,
                                            independent_path, pending, boundary_source)
    fresh_compact_path = "verification/compact-fresh-source-build-v1.json"
    fresh_roots = (fresh_compact_roots(docs, fresh_compact_path, index, roots, compact_sources,
                                      independent_path, pending, boundary_source)
                   if (docs / fresh_compact_path).is_file() else set())
    boundary_split_path = "verification/compact-boundary-split-v1.json"
    validate_boundary_split(docs, boundary_split_path, retained_compact_path, boundary_source)
    comparator_path = "verification/theorem-1-1-hosted-comparator-v1.json"
    comparator = json.loads((docs / comparator_path).read_bytes())
    if comparator["job_conclusion"] != "success" or comparator["sandboxed_comparator_exit_code"] != 0:
        raise ValueError("The hosted Comparator evidence has no successful verdict")

    historic_path = "verification/historical-evidence-v1.json"
    historic = json.loads((docs / historic_path).read_bytes())
    require_successful_evidence(historic["run"], docs / "verification")
    archived_axioms = historic["archived_axioms"]
    if (historic["archive_sha256"] != release["archive"]["sha256"]
            or set(archived_axioms) != set(roots)
            or any(set(row) - AXIOMS for row in archived_axioms.values())
            or set(historic["theorem_1_1_exports"]) != {"challenge", "solution"}
            or any(spec["sha256"] != comparator[kind + "_sha256"]
                   for kind, spec in historic["theorem_1_1_exports"].items())):
        raise ValueError("The historic axiom or export results differ from the published evidence")

    declarations = {}
    for name, locator in sorted(roots.items()):
        declarations[name] = {
            "source_locator": {key: locator[key] for key in ("file", "line", "sha256")},
            "artifact_integrity": check("verified_bytes", "numbered-results.json", locator["sha256"]),
            "archived_lean_evidence": check("archived", archive_path),
            "archived_axioms": {"evidence": historic_path, "allowed": archived_axioms[name]},
            "source_build": check("compact_rebuild", compact_path) if name in built else check("unlisted"),
            "lean_import": check("unlisted"),
            "downstream_application": check("unlisted"),
            "statement_comparison": check("unlisted"),
            "comparator": check("unlisted"),
            "proof_export": check("unlisted"),
            "kernel_replay": check("unlisted"),
        }
        if name in fresh_roots:
            declarations[name]["expanded_compact_build"] = check(
                "fresh_compact_build", fresh_compact_path, "Fresh compilation of 209 compact sources and an exact eight-root axiom check"
            )
        elif name in expanded_roots:
            declarations[name]["expanded_compact_build"] = check(
                "compact_retained_boundary", retained_compact_path, "Fresh source and named-root check in the compact library with one retained boundary object"
            )

    quad = declarations["PublicationFormalization.H1053.h1053QuadraticFull"]
    quad_statement_path = "verification/theorem-1-1-statement-match-v1.json"
    quad_statement = json.loads((docs / quad_statement_path).read_bytes())
    quad["comparison_targets"] = comparison_targets(
        "comparator.json", quad_statement["source_sha256"]["comparator.json"], [quad_statement["declaration"]]
    )[0]
    if (quad_statement["comparison"]["exit_code"] != 0
            or quad["comparison_targets"]["definitions"] != quad_statement["comparison"]["exact_definition_bodies"]
            or quad_statement["exports"] != historic["theorem_1_1_exports"]
            or quad_statement["toolchain"] != comparator["toolchain"]
            or quad_statement["declaration"] != comparator["theorem"]):
        raise ValueError("Theorem 1.1 compared different definitions from its pinned configuration")
    hosted = [name.casefold() for name in comparator["accepted_by"]]
    original_kernel_rows = quad_statement["solution_export_kernel_replays"]
    expected_modes = {name.casefold() for name in KERNEL_LABELS.values()}
    if (len(hosted) != len(expected_modes) or set(hosted) != expected_modes
            or len(original_kernel_rows) != len(expected_modes)
            or {row["name"].casefold() for row in original_kernel_rows} != expected_modes
            or any(row["exit_code"] != 0 for row in original_kernel_rows)):
        raise ValueError("Theorem 1.1 lacks all six kernel verdicts on the recorded export pair")
    quad.update(
        lean_import=check("checked", compact_path),
        downstream_application=check(
            "local_consumer", compact_path, "Separate Lake project using a local source dependency"
        ),
        statement_comparison=check("checked", quad_statement_path),
        comparator=check("hosted_exports", comparator_path),
        proof_export=check("paired_exports", historic_path, "Pinned Challenge and Solution exports"),
        proof_exports=historic["theorem_1_1_exports"],
        kernel_replay=check("hosted_exports", comparator_path, "Six recorded kernel checkers"),
    )
    quad["kernel_replay"]["kernels"] = dict.fromkeys(KERNEL_LABELS, 0)
    quadratic_control_path = "verification/theorem-1-1-strict-bound-v1.json"
    quadratic_control = json.loads((docs / quadratic_control_path).read_bytes())
    require_successful_evidence(quadratic_control["run"], docs / "verification")
    if (quadratic_control["declarations"] != ["PublicationFormalization.H1053.h1053QuadraticFull"]
            or not quadratic_control["negative_bound_rejected"]):
        raise ValueError("Invalid quadratic strict-bound control")
    quad["negative_control"] = check(
        "lean_type_check", quadratic_control_path, "Weakened bound rejected at B = 2 and n = 4"
    )
    mixed_application_path = "verification/theorem-1-2-reader-application-v1.json"
    mixed_application = json.loads((docs / mixed_application_path).read_bytes())
    require_successful_evidence(mixed_application["run"], docs / "verification")
    mixed = declarations[mixed_application["applied_declaration"]]
    mixed_axiom_path = "verification/theorem-1-2-live-axioms-v1.json"
    mixed_axiom = json.loads((docs / mixed_axiom_path).read_bytes())
    require_successful_evidence(mixed_axiom["run"], docs / "verification")
    if (mixed_axiom["schema"] != "h1053-theorem-1-2-live-axioms-v1"
            or mixed_axiom["declaration"] != mixed_application["applied_declaration"]
            or set(mixed_axiom["axioms"]) != AXIOMS
            or mixed_axiom["verified_members_manifest_sha256"]
            != mixed_application["verified_closure"]["terminal_manifest_sha256"].lower()):
        raise ValueError("Invalid direct V55 axiom evidence")
    mixed["lean_import"] = check("retained_objects", mixed_axiom_path, "Direct import of the verified V55 closure")
    mixed["live_axioms"] = {"evidence": mixed_axiom_path, "allowed": mixed_axiom["axioms"]}
    mixed["downstream_application"] = check(
        "archive_application", mixed_application_path,
        "Six cubics, seven quadrics and seventeen late forms over the rationals"
    )
    mixed_export_path = "verification/theorem-1-2-export-attempt-v1.json"
    mixed_export = json.loads((docs / mixed_export_path).read_bytes())
    require_evidence(mixed_export["run"], docs / "verification", mixed_export["inputs_sha256"], 1)
    if (mixed_export["schema"] != "h1053-theorem-1-2-export-attempt-v1"
            or mixed_export["archived_declaration"] != mixed_application["applied_declaration"]
            or mixed_export["verified_members_manifest_sha256"]
            != mixed_application["verified_closure"]["terminal_manifest_sha256"].lower()
            or mixed_export["verified_closure_members"] != mixed_application["verified_closure"]["closure_members"]
            or mixed_export["export"]["challenge"]["exit_code"] != 0
            or mixed_export["export"]["challenge"]["size_bytes"] <= 0
            or mixed_export["export"]["solution"]["exit_code"] != 1
            or mixed_export["export"]["solution"]["size_bytes"] != 0
            or any(mixed_export[stage] != "not_run" for stage in ("comparison", "comparator", "kernel_replay"))):
        raise ValueError("Invalid mixed-base export attempt evidence")
    mixed["proof_export"] = check(
        "challenge_export_only", mixed_export_path, "Solution export stopped while importing the V55 closure"
    )
    mixed_config = "comparator/archived/mixed-b9.json"
    mixed["comparison_targets"] = comparison_targets(
        mixed_config, mixed_export["inputs_sha256"][mixed_config], [mixed_export["comparison_target"]]
    )[0]
    mixed_no_ir_path = "verification/theorem-1-2-no-ir-export-v1.json"
    mixed_no_ir = json.loads((docs / mixed_no_ir_path).read_bytes())
    require_evidence(mixed_no_ir["run"], docs / "verification", None, 1)
    if (mixed_no_ir["schema"] != "h1053-theorem-1-2-no-ir-export-v1"
            or mixed_no_ir["baseline_attempt"] != mixed_export_path.split("/")[-1]
            or mixed_no_ir["verified_members_manifest_sha256"] != mixed_export["verified_members_manifest_sha256"]
            or mixed_no_ir["challenge"]["sha256"] != mixed_export["export"]["challenge"]["sha256"]
            or mixed_no_ir["challenge"]["size_bytes"] != mixed_export["export"]["challenge"]["size_bytes"]
            or mixed_no_ir["challenge"]["exit_code"] != 0
            or mixed_no_ir["solution"]["exit_code"] != 1
            or mixed_no_ir["solution"]["size_bytes"] != 0
            or any(mixed_no_ir[stage] != "not_run" for stage in ("comparison", "comparator", "kernel_replay"))):
        raise ValueError("Invalid mixed-base export control evidence")
    mixed["proof_export"]["additional_attempt"] = mixed_no_ir_path
    readers_path = "verification/reader-applications-v2.json"
    readers = json.loads((docs / readers_path).read_bytes())
    compact_run = readers["compact"]
    archive_run = readers["archive_import"]
    for run in (compact_run, archive_run, readers["expanded_package_verification"],
                *readers["new_source_compilations"]):
        require_successful_evidence(run, docs / "verification")
    for name in compact_run["built_declarations"]:
        declarations[name].update(
            source_build=check("targeted_build", readers_path, "Compiled the exact source with retained dependencies"),
            lean_import=check("checked", readers_path),
            downstream_application=check(
                "local_consumer", readers_path, "Separate Lake project using a local source dependency"
            ),
        )
    for name in archive_run["imported_declarations"]:
        declarations[name]["lean_import"] = check("retained_objects", readers_path)
    declarations[archive_run["applied_declaration"]]["downstream_application"] = check(
        "archive_application", readers_path, "Applied from a reader file using the restored proof project"
    )
    two_late_application_path = "verification/theorem-9-11-degree150-application-v1.json"
    two_late = json.loads((docs / two_late_application_path).read_bytes())
    require_successful_evidence(two_late["run"], docs / "verification")
    expected_two_late = {
        entry["name"] for row in rows if row["label"] == "Theorem 9.11" for entry in row["lean_declarations"]
    }
    if (set(two_late["declarations"]) != expected_two_late
            or two_late["source"] not in two_late["run"]["inputs_sha256"]
            or set(two_late["observed_axioms"]) - AXIOMS):
        raise ValueError("The degree-150 application does not cover both Theorem 9.11 declarations")
    for name in two_late["declarations"]:
        declarations[name]["downstream_application"] = check(
            "archive_application", two_late_application_path, "Degree-150 application with explicit profile and first-rank premise"
        )
    grid_application_path = "verification/theorem-9-10-degree82-application-v1.json"
    grid = json.loads((docs / grid_application_path).read_bytes())
    require_successful_evidence(grid["run"], docs / "verification")
    grid_declaration, = next(row for row in rows if row["label"] == "Theorem 9.10")["lean_declarations"]
    if (grid["schema"] != "h1053-theorem-9-10-degree82-application-v1"
            or grid["declaration"] != grid_declaration["name"]
            or grid["source"] not in grid["run"]["inputs_sha256"]
            or set(grid["observed_axioms"]) != AXIOMS):
        raise ValueError("Invalid Theorem 9.10 degree-82 application evidence")
    declarations[grid["declaration"]]["downstream_application"] = check(
        "archive_application", grid_application_path, "Degree-82 dimension 53839 under the interpolation and low-profile hypotheses"
    )
    for version in (1, 2):
        git_reader_path = f"verification/git-reader-applications-v{version}.json"
        git_reader = json.loads((docs / git_reader_path).read_bytes())
        require_successful_evidence(git_reader["run"], docs / "verification", git_reader["inputs_sha256"])
        for name in git_reader["applications"]:
            declarations[name]["downstream_application"] = check(
                "git_consumer", git_reader_path, "Independent Git consumer at the exact public revision with retained objects"
            )

    paired_application_path = "verification/corollary-9-12-reader-application-v1.json"
    paired = json.loads((docs / paired_application_path).read_bytes())
    require_successful_evidence(paired["run"], docs / "verification")
    if (paired["schema"] != "h1053-corollary-9-12-reader-application-v1"
            or paired["example"] not in paired["run"]["inputs_sha256"]
            or set(paired["observed_axioms"]) - AXIOMS):
        raise ValueError("Invalid Corollary 9.12 reader evidence")
    declarations[paired["applied_declaration"]]["downstream_application"] = check(
        "archive_application", paired_application_path, "Degree 150 on two bases under identical Hilbert and first-rank hypotheses"
    )

    retained_imports_path = "verification/retained-root-imports-v2.json"
    retained_imports = json.loads((docs / retained_imports_path).read_bytes())
    if (retained_imports["schema"] != "h1053-retained-root-imports-v2"
            or sha(docs / "verification" / retained_imports["log"]) != retained_imports["sha256"]
            or any(sha(ROOT / path) != digest for path, digest in retained_imports["inputs_sha256"].items())):
        raise ValueError("Invalid live retained-root import evidence")
    live_axioms = set()
    for module, record in retained_imports["modules"].items():
        closure = record["verified_closure"]
        if (record["exit_code"] != 0 or not record["live_axioms"]
                or not closure["receipts"] or closure["closure_members"] <= 0):
            raise ValueError(f"Incomplete retained import evidence: {module}")
        for name, used in record["live_axioms"].items():
            source = roots[name]
            if (name in live_axioms or set(used) - AXIOMS
                    or source["file"] != record["source"]
                    or source["sha256"].lower() != record["source_sha256"]):
                raise ValueError(f"Retained import differs from the published declaration: {name}")
            live_axioms.add(name)
            entry = declarations[name]
            entry["live_axioms"] = {"evidence": retained_imports_path, "allowed": used}
            entry["lean_import"] = check("retained_objects", retained_imports_path, "Exact archived closure verified")
    if len(live_axioms) != retained_imports["declarations"]:
        raise ValueError("Retained import declaration count differs")
    if (mixed_axiom["declaration"] in live_axioms
            or live_axioms | {mixed_axiom["declaration"]} != declarations.keys()):
        raise ValueError("Direct axiom evidence does not cover the declaration inventory")
    reader_paths = (
        "verification/squarefree-lefschetz-application-v1.json",
        "verification/squarefree-pairing-application-v1.json",
        "verification/fixed-avoidance-degree-four-application-v1.json",
        "verification/two-step-degree83-application-v1.json",
        "verification/three-step-degree151-application-v1.json",
        "verification/regular-window-degree50-application-v1.json",
        "verification/subset-average-application-v1.json",
        "verification/linear-blocks-rank-five-application-v1.json",
        "verification/square-zero-coordinate-torsion-application-v1.json",
        "verification/coordinate-shortening-application-v1.json",
        "verification/coordinate-tail-rank-twelve-application-v1.json",
        "verification/all-cubic-shadow-application-v1.json",
        "verification/capped-hybrid-rank-zero-application-v1.json",
        "verification/mixed-minimum-rank-two-application-v1.json",
        "verification/graded-consequences-application-v1.json",
        "verification/rank-reduction-single-quartic-application-v1.json",
        "verification/cokernel-budget-application-v1.json",
        "verification/joint-cokernel-zero-application-v1.json",
        "verification/kernel-products-zero-budget-application-v1.json",
        "verification/vector-ideal-proper-application-v1.json",
        "verification/low-product-window-application-v1.json",
        "verification/low-product-descent-application-v1.json",
        "verification/empty-free-window-application-v1.json",
    )
    for path in reader_paths:
        application = json.loads((docs / path).read_bytes())
        run = application["run"]
        require_successful_evidence(run, docs / "verification")
        name = application["applied_declaration"]
        applied = application.get("applied_declarations", [name])
        consequences = application.get("consequences", [application["consequence"]])
        source = roots[name]["file"]
        module = source.rsplit("/", 1)[-1].removesuffix(".lean")
        expected_labels = [row["label"] for row in rows if any(entry["name"] in applied for entry in row["lean_declarations"])]
        reports = TRACE.findall((docs / "verification" / run["log"]).read_text())
        observed_axioms = sorted({item.strip() for _, raw in reports for item in raw.split(",") if item.strip()})
        provenance = application["proof_object_provenance"]
        from_compact = "docs/" + independent_path in run["inputs_sha256"]
        if from_compact:
            if source not in provenance or any(item != {"source_sha256": rebuilt[filename],
                                                        "olean_sha256": independent["olean_sha256"][filename]}
                                               for filename, item in provenance.items()):
                raise ValueError(f"Invalid compact reader proof objects: {path}")
        elif provenance != retained_imports["modules"][module]["verified_closure"]:
            raise ValueError(f"Invalid archived reader proof objects: {path}")
        if (application["schema"] != "h1053-bound-reader-application-v1"
                or application["results"] != expected_labels or application["source"] not in run["inputs_sha256"]
                or not applied or applied[0] != name or len(set(applied)) != len(applied)
                or len(reports) != len(consequences)
                or any(not report[0].endswith(".H1053Consumer." + consequence)
                       for report, consequence in zip(reports, consequences, strict=True))
                or observed_axioms != application["axioms"] or set(application["axioms"]) - AXIOMS):
            raise ValueError(f"Invalid pinned reader application: {path}")
        state = "compact_application" if from_compact else "archive_application"
        for covered in applied:
            declarations[covered]["downstream_application"] = check(state, path, application["scope"])
    local_receipts = (
        "corollary-6-7-local-check-v2.json",
        "theorem-6-3-local-check-v1.json",
        "theorem-9-2-local-check-v1.json",
    )
    for receipt in local_receipts:
        local_path = "verification/" + receipt
        local = json.loads((docs / local_path).read_bytes())
        type_check = local["local_type_check"]
        for run in (local["source_build"], type_check):
            require_successful_evidence(run, docs / "verification", local["inputs_sha256"])
        if not type_check["strict_type_match"] or not type_check["negative_control_rejected_as_type_mismatch"]:
            raise ValueError(f"The type comparison is incomplete: {receipt}")
        entry = declarations[local["published_declaration"]]
        entry["statement_comparison"] = check(
            "lean_type_check", local_path, "Exact type matched and the modified bound was rejected"
        )
        entry["negative_control"] = check("lean_type_check", local_path, "Modified bound rejected")
    archived_path = "verification/archived-comparator-local-v1.json"
    archived = json.loads((docs / archived_path).read_bytes())
    archived_checks = archived["local_type_controls"]
    for run in (archived_checks, *archived["challenge_checks"].values(),
                archived["solution_checks"]["two_late"]):
        require_successful_evidence(run, docs / "verification", archived["inputs_sha256"])
    if archived["lean_archive_sha256"] != archive["lean_archive"]["sha256"]:
        raise ValueError("The archived comparison route refers to the wrong proof archive")
    for name, scope in archived_checks["negative_controls"].items():
        entry = declarations[name]
        entry["statement_comparison"] = check("lean_type_check", archived_path, scope)
        entry["negative_control"] = check("lean_type_check", archived_path, scope)

    for receipt_path in sorted((docs / "verification").glob("*-native-proof-replay-v1.json")):
        add_native_replay(docs, declarations, receipt_path.relative_to(docs).as_posix())
    add_two_late_newer_kernels(docs, declarations)

    witness_path = "verification/reader-witnesses-v1.json"
    witnesses = json.loads((docs / witness_path).read_bytes())
    require_successful_evidence(witnesses["run"], docs / "verification")
    theorem_ids = {row["label"].removeprefix("Theorem ") for row in rows
                   if row["label"].startswith("Theorem ")}
    if set(witnesses["theorems"]) != theorem_ids or len(witnesses["theorems"]) != len(theorem_ids):
        raise ValueError("The witness replay must cover precisely the numbered theorems")
    witness_results = json.loads((ROOT / "examples/witnesses/expected.json").read_bytes())["results"]
    for label, degree in (("9.5", 8), ("9.6", 20)):
        native_path = f"verification/theorem-{label.replace('.', '-')}-native-proof-replay-v1.json"
        native = json.loads((docs / native_path).read_bytes())
        path = f"verification/theorem-{label.replace('.', '-')}-degree{degree}-application-v1.json"
        application = json.loads((docs / path).read_bytes())
        run = application["run"]
        require_successful_evidence(run, docs / "verification")
        publication = next(row for row in rows if row["label"] == f"Theorem {label}")
        target, = publication["lean_declarations"]
        if (application["schema"] != "h1053-early-relation-reader-application-v1"
                or application["result"] != publication["label"] or application["declaration"] != target["name"]
                or application["source"] not in run["inputs_sha256"] or set(application["observed_axioms"]) - AXIOMS
                or application["verified_closure"] != native["verified_closure"]
                or application["degree"] != degree or application["quotient_dimension"] != 0
                or application["witness_matrix_sha256"] != witness_results[label]["matrix_sha256"]):
            raise ValueError(f"Invalid pinned reader application for Theorem {label}")
        declarations[target["name"]]["downstream_application"] = check(
            "archive_application", path, f"Degree-{degree} quotient dimension zero under the explicit reader hypotheses"
        )
    if any(entry["downstream_application"]["state"] == "unlisted" for entry in declarations.values()):
        raise ValueError("Every published declaration needs a checked reader application")
    enhanced = {entry["name"] for row in rows
                if row["label"].startswith("Theorem ") or row["label"] in {"Corollary 6.7", "Corollary 9.12"}
                for entry in row["lean_declarations"]}
    if len(enhanced) != 15 or any(declarations[name].get("negative_control", {}).get("state") != "lean_type_check"
                                  for name in enhanced):
        raise ValueError("A declaration in scope is missing its Lean negative control")
    if enhanced != {name for name, entry in declarations.items() if "comparison_targets" in entry}:
        raise ValueError("The exact comparison configurations do not cover the enhanced result set")
    challenge_path = "verification/independent-challenges-v1.json"
    add_challenge_independence(docs, declarations, enhanced, challenge_path,
                               archive["lean_archive"], mixed_export["export"]["challenge"])
    definition_path = "verification/definition-dependency-comparison-v1.json"
    add_definition_dependencies(docs, declarations, enhanced, definition_path)
    v55_exports_path = "verification/theorem-1-2-v55-exports-v1.json"
    if (docs / v55_exports_path).is_file():
        transfer = verify_v55_exports(docs / v55_exports_path)
        mixed["proof_exports"] = transfer["exports"]
        mixed["proof_export"] = check("paired_exports", v55_exports_path, "Exact Challenge and assembled V55 Solution")
        mixed["proof_export"]["additional_attempt"] = mixed_no_ir_path
        axioms_path = "verification/theorem-1-2-v55-solution-axioms-v1.json"
        if (docs / axioms_path).is_file():
            mixed["proof_export"]["axiom_inventory"] = {
                "evidence": axioms_path,
                "axioms": verify_v55_solution_axioms(docs / axioms_path, transfer),
                "scope": "Axiom declarations present in the exact Solution export",
            }
        comparison_attempt = "verification/theorem-1-2-v55-comparison-attempt-v1.json"
        if (docs / comparison_attempt).is_file():
            verify_v55_comparison_attempt(docs / comparison_attempt, transfer["exports"])
            mixed["statement_comparison"] = check("native_comparison_resource_limit", comparison_attempt,
                                                   "Exact pair supplied to Lean; the comparison exhausted its 24 GiB budget")
        closure_path = "verification/theorem-1-2-v55-definition-closure-v1.json"
        if (docs / closure_path).is_file():
            verify_v55_definition_prefix(docs / closure_path, transfer["exports"])
            mixed["statement_comparison"] = check("exported_wrapper_match", closure_path,
                                                   "Exact type and level parameters of the exported wrapper")
            if (docs / comparison_attempt).is_file():
                mixed["statement_comparison"]["previous_attempt"] = comparison_attempt
            mixed["definition_dependency_comparison"] = check(
                "definition_closure", closure_path, "Exact Lake comparison of configured definitions and theorem-type dependencies"
            )
    repaired_path = "verification/theorem-1-2-v55-repaired-exports-v2.json"
    if (docs / repaired_path).is_file():
        transfer = verify_v55_repaired_exports(docs / repaired_path)
        reproduction_path = "verification/theorem-1-2-v55-portable-repair-reproduction-v2.json"
        verify_portable_reproduction(docs / reproduction_path, transfer)
        repaired_axioms_path = "verification/theorem-1-2-v55-repaired-solution-axioms-v2.json"
        repaired_axioms = verify_repaired_axioms(docs / repaired_axioms_path, transfer)
        challenge_boundary_path = "verification/theorem-1-2-v55-challenge-boundary-v1.json"
        verify_challenge_boundary(docs / challenge_boundary_path, transfer)
        repaired_closure_path = "verification/theorem-1-2-v55-repaired-definition-closure-v2.json"
        verify_repaired_definition_comparison(docs / repaired_closure_path, transfer)
        inventory_path = "verification/theorem-1-2-v55-full-native-inventory-v1.json"
        verify_full_inventory(docs / inventory_path, transfer)
        linux_preflight_path = "verification/theorem-1-2-v55-repaired-linux-preflight-v1.json"
        verify_linux_preflight(docs / linux_preflight_path, transfer)
        mixed["proof_exports"] = transfer["exports"]
        mixed["proof_export"] = check(
            "paired_exports", repaired_path, "Exact unchanged Challenge and independently reproduced repaired V55 Solution"
        )
        mixed["proof_export"].update(
            original_transfer=v55_exports_path,
            intermediate_repair="verification/theorem-1-2-v55-repaired-exports-v1.json",
            additional_attempt=mixed_no_ir_path,
            reconstruction_reproduction=reproduction_path,
            native_inventory=inventory_path,
            challenge_boundary=challenge_boundary_path,
            linux_preflight=linux_preflight_path,
            affected_proof_scope="Two regenerated proof dependency closures checked in Lean and Lean4Lean",
            axiom_inventory={
                "evidence": repaired_axioms_path,
                "axioms": repaired_axioms,
                "scope": "Axiom declarations present in the complete repaired Solution export",
            },
        )
        mixed["statement_comparison"] = check(
            "exported_wrapper_match", repaired_closure_path, "Exact repaired wrapper type and level parameters"
        )
        mixed["statement_comparison"]["previous_attempt"] = comparison_attempt
        mixed["definition_dependency_comparison"] = check(
            "definition_closure", repaired_closure_path,
            "Exact Lake comparison of configured definitions and theorem-type dependencies in the repaired pair"
        )
    v55_native_path = "verification/theorem-1-2-v55-native-v1.json"
    if (docs / v55_native_path).is_file():
        add_v55_native(docs, mixed, v55_native_path)
    individual_modes = {mode: f"verification/theorem-1-2-v55-kernels/{mode}.json" for mode in KERNEL_LABELS}
    mode_receipts = {mode: path for mode, path in individual_modes.items() if (docs / path).is_file()}
    if mode_receipts:
        if not (docs / v55_exports_path).is_file() or mixed["proof_exports"] != transfer["exports"]:
            raise ValueError("An individual kernel verdict has no matching V55 export pair")
        for mode, path in mode_receipts.items():
            if (docs / repaired_path).is_file():
                verify_repaired_full_mode(docs / path, mode, transfer)
            else:
                verify_v55_kernel_mode(docs / path, mode, transfer)
        accepted = mixed["kernel_replay"].get("kernels", {}) | dict.fromkeys(mode_receipts, 0)
        state = "native_kernel_replay" if accepted.keys() == KERNEL_LABELS.keys() else "native_kernel_partial"
        mixed["kernel_replay"] = {**mixed["kernel_replay"], "state": state, "kernels": accepted,
                                  "mode_receipts": mode_receipts}
    add_sandboxed_runs(docs, declarations)
    repaired_comparator_path = "verification/theorem-1-2-v55-repaired-linux-comparator-v1.json"
    if (docs / repaired_comparator_path).is_file():
        if not (docs / repaired_path).is_file():
            raise ValueError("The repaired Comparator receipt requires the exact repaired export pair")
        verify_repaired_linux_comparator(docs / repaired_comparator_path, transfer)
        mixed["comparator"] = check("sandboxed_comparator", repaired_comparator_path,
                                   "Stock Linux Comparator for the entire exact reconstructed pair")
        # The Comparator validator requires the full stock Lean kernel's own
        # terminal acceptance marker on the identical Solution export.
        kernel = mixed["kernel_replay"]
        if "lean-default" not in kernel.get("kernels", {}):
            if kernel["state"] == "unlisted":
                kernel = check("sandboxed_default_kernel", repaired_comparator_path,
                               "Full stock Lean default replay within the sandboxed Comparator")
            kernel.setdefault("kernels", {})["lean-default"] = 0
        kernel["sandboxed_default_evidence"] = repaired_comparator_path
        mixed["kernel_replay"] = kernel
    leck_path = "verification/theorem-1-2-v55-leck-partitioned-replay-v1.json"
    if not (docs / leck_path).is_file():
        leck_path = "verification/theorem-1-2-v55-leck-full-replay-v1.json"
    if (docs / leck_path).is_file():
        if not (docs / repaired_path).is_file():
            raise ValueError("The Leck verdict requires the exact repaired export pair")
        verify_leck_receipt(docs / leck_path, transfer)
        kernel = mixed["kernel_replay"]
        if kernel["state"] == "unlisted":
            kernel = check("independent_leck_kernel", leck_path,
                           "Full independent Leck replay of the exact reordered Solution records")
        kernel["independent_leck_evidence"] = leck_path
        mixed["kernel_replay"] = kernel
        if mixed["comparator"]["state"] == "unlisted":
            mixed["comparator"] = check(
                "independent_pair_comparison", leck_path,
                "Exact type, definition and axiom comparisons with the independent Leck replay route"
            )
    finite_path = "verification/mixed-b9-finite-replay-v1.json"
    finite = json.loads((docs / finite_path).read_bytes())
    require_successful_evidence(finite["run"], docs / "verification")
    if (finite["transcripts_replayed"] != 274 or finite["endpoints"]["obligations"] != 402
            or finite["endpoints"]["unique_lists"] != 387):
        raise ValueError("The mixed-base replay does not cover the full published finite index")
    finite_link_path = "verification/mixed-b9-finite-proof-bindings-v1.json"
    finite_links = load_calculation(docs, finite_link_path, "h1053-mixed-b9-finite-proof-bindings-v1", "result")
    if (any(finite_links["rank_directions"].get(key) != value for key, value in finite["endpoints"].items())
            or finite_links["source_requests"] != finite["transcripts_replayed"]
            or finite_links["source_files"] != finite["lean_sources"]
            or finite_links["direct_requests"] + finite_links["adapted_requests"] != finite_links["source_requests"]
            or finite_links["rooted_proof_graph"]["distinct_rank_declarations_on_rooted_graph"] != 213):
        raise ValueError("The mixed-base proof bindings do not match the independent finite replay")

    statement_path = "verification/manuscript-statement-text-v1.json"
    statements = json.loads((docs / statement_path).read_bytes())
    require_successful_evidence(statements["run"], docs / "verification")
    if (statements["identical_statement_environments"] != len(rows)
            or statements["lean_source_locators_verified"] != len(roots)
            or statements["run"]["inputs_sha256"].get("docs/numbered-results-navigation.json")
            != sha(navigation_path)):
        raise ValueError("The exact TeX statement audit does not match the Lean index")
    location_keys = {
        "pinned": ("pdf_destination", "pdf_page"),
        "editorial": ("destination", "page"),
    }
    if ([item["tex_sha256"] for item in statements["editions"]] !=
            [navigation[key].lower() for key in ("published_tex_sha256", "editorial_tex_sha256")]):
        raise ValueError("The TeX statement audit refers to different editions")

    other_path = "verification/other-reader-results-v2.json"
    other = load_calculation(docs, other_path, "h1053-other-reader-results-v2", "results")
    if set(other) != {row["label"] for row in rows if not row["label"].startswith("Theorem ")}:
        raise ValueError("The additional calculations do not cover the exact non-theorem set")

    pairing_path = "verification/theorem-9-10-pairing-v1.json"
    pairing = json.loads((docs / pairing_path).read_bytes())
    require_successful_evidence(pairing["run"], docs / "verification")
    if (pairing["result"]["first_rank"], pairing["result"]["joint_rank"],
            pairing["result"]["quotient_dimension"]) != (16, 17, 53839):
        raise ValueError("The fixed-grid multiplication pairing differs")
    grid_basis_path = "verification/theorem-9-10-grid-basis-v1.json"
    grid_basis = load_calculation(docs, grid_basis_path, "h1053-theorem-9-10-grid-basis-v1", "result")
    if (grid_basis["first_minor_determinant"], grid_basis["joint_minor_determinant"]) != (1, 2) or any(
        grid_basis[key] != pairing["result"][key] for key in ("first_rank", "joint_rank", "quotient_dimension")
    ):
        raise ValueError("The exact fixed-grid rank minors differ from the pairing receipt")
    two_late_numeric_path = "verification/theorem-9-11-specialization-v1.json"
    two_late_numeric = load_calculation(docs, two_late_numeric_path, "h1053-theorem-9-11-specialization-v1", "result")
    paired_numeric_path = "verification/corollary-9-12-specialization-v1.json"
    paired_numeric = load_calculation(docs, paired_numeric_path, "h1053-corollary-9-12-specialization-v1", "result")

    prime_path = "verification/prime-avoidance-application-v1.json"
    prime = load_calculation(docs, prime_path, "h1053-prime-avoidance-application-v1", "result")
    profile_path = "verification/profile-formula-applications-v1.json"
    profiles = load_calculation(docs, profile_path, "h1053-profile-formula-applications-v1", "results")
    dense_path = "verification/dense-integer-minors-v1.json"
    dense = load_calculation(docs, dense_path, "h1053-dense-integer-minors-v1", "result")
    cases = json.loads((ROOT / "examples/witnesses/expected.json").read_bytes())["results"]
    if dense["prime"] != 101 or dense["theorems"].keys() != {"1.1", "6.3", "9.5", "9.6"}:
        raise ValueError("The integer minor receipt covers different specializations")
    for label, specialization in dense["theorems"].items():
        if (any(specialization[key] != cases[label][key]
                for key in ("matrix_sha256", "ranks", "quotient_dimensions"))
                or [minor["degree"] for minor in specialization["minors"]]
                != [degree for degree, rank in enumerate(specialization["ranks"]) if rank]
                or any(not 0 < minor["determinant_mod_101"] == int(minor["integer_determinant"]) % 101
                       for minor in specialization["minors"])):
            raise ValueError(f"The integer minors or their ranks differ for Theorem {label}")
    late_case = cases["9.11"]
    if (two_late_numeric["matrix_sha256"] != late_case["matrix_sha256"]
            or two_late_numeric["target_degree"] != late_case["degree"]
            or two_late_numeric["first_minor"]["size"] != late_case["first_rank"]
            or two_late_numeric["combined_minor"]["size"] != late_case["rank"]
            or two_late_numeric["quotient_dimension"] != late_case["quotient_dimension"]
            or any(two_late_numeric[key]["determinant_in_pivot_order"] != 1
                   for key in ("first_minor", "combined_minor"))):
        raise ValueError("The two late-degree minors differ from the fixed specialization")
    paired_data = paired_numeric["invariant_data"]
    if (paired_numeric["first_late_forms_sha256"] != two_late_numeric["coefficient_table_sha256"]
            or paired_numeric["target_degree"] != late_case["degree"]
            or paired_data["hilbert_degree_zero"] != 1
            or (paired_data["first_rank"], paired_data["joint_rank"], paired_data["degree_150_quotient_dimension"])
            != (late_case["first_rank"], late_case["rank"], late_case["quotient_dimension"])):
        raise ValueError("The paired-base transport differs from the fixed degree-150 specialization")
    if prime["quadratic_hessian_determinant"] != 2 or prime["first_nonpositive_degree"] != 4:
        raise ValueError("The prime and avoidance example has different arithmetic")
    for label in ("9.2", "9.4"):
        if (prime["multiplication_ranks"], prime["quotient_dimensions"]) != (
                cases[label]["ranks"], cases[label]["quotient_dimensions"]):
            raise ValueError(f"Witness ranks or quotient dimensions changed for Theorem {label}")
    binding = {"checked_layer": "degree", "matrix_rank": "rank", "quotient_dimension": "quotient_dimension",
               "matrix_sha256": "matrix_sha256", "pivot_sha256": "pivot_sha256"}
    if set(profiles) != {"9.7", "9.8", "9.9"} or any(
        row["minimum_untruncated_coefficient"] <= 0 or any(row[key] != cases[label][target] for key, target in binding.items())
        for label, row in profiles.items()
    ):
        raise ValueError("The sparse witness and theorem formula correspondence differs")
    specializations = {"Theorem 1.2": finite_path, "Theorem 9.10": pairing_path,
                       "Theorem 9.11": two_late_numeric_path, "Corollary 9.12": paired_numeric_path,
                       **{f"Theorem {label}": dense_path for label in dense["theorems"]},
                       "Theorem 9.2": prime_path, "Theorem 9.4": prime_path,
                       **{f"Theorem {label}": profile_path for label in profiles},
                       "Example 1.3": "TWO-CUBICS.md#compute-the-quotient"}

    results = []
    for row, editorial in zip(rows, editorial_rows, strict=True):
        label = row["label"]
        slug = label.lower().replace(" ", "-").replace(".", "")
        arithmetic = (check("calculation", other_path, "Replay the named case or boundary test")
                      if label in other else check("unlisted"))
        if label in ARITHMETIC:
            state, scope = ARITHMETIC[label]
            evidence = specializations.get(label, witness_path if label.startswith("Theorem ") else other_path)
            arithmetic = check(state, evidence, scope)
        if label == "Theorem 1.2":
            arithmetic["proof_bindings"] = finite_link_path
        if label == "Theorem 9.10":
            arithmetic["grid_basis"] = grid_basis_path
        locations = {}
        for edition, location, kind in zip(
            statements["editions"], (row, editorial["editorial_location"]), location_keys, strict=True
        ):
            destination, page = location_keys[kind]
            locations[edition["edition"]] = {
                "doi": edition["doi"], "page": location[page], "destination": location[destination],
                "tex_first_line": location["tex_first_line"], "tex_last_line": location["tex_last_line"],
            }
        results.append(
            {
                "label": label,
                "declarations": [entry["name"] for entry in row["lean_declarations"]],
                "manuscript_locations": {"statement_sha256": row["statement_sha256"], "editions": locations},
                "checks": {
                    "mathematical_correspondence": check("documented", f"RESULT-NOTES.md#{slug}"),
                    "arithmetic_certificate": arithmetic,
                },
            }
        )
    browser_path = "verification/browser-local-acceptance-v4.json"
    browser_check = json.loads((docs / browser_path).read_bytes())
    browser_late = browser_check["observed"]["certified_two_late_degrees"]
    if (browser_check["schema"] != "h1053-browser-local-acceptance-v4"
            or browser_check["previous_receipt"]["sha256"] != sha(docs / "verification/browser-local-acceptance-v3.json")
            or browser_check["observed"]["edition_links"] != {"manuscript": "https://doi.org/10.5281/zenodo.25433184",
                "published_indexes": "https://zenodo.org/records/25433184/files/H1053-v0.1.2.zip",
                "endpoint_obligations_visible": 402, "distinct_endpoint_lists_visible": 387}
            or browser_late["input_invalidation"] != {"changed_layer": 5, "prior_theorem_results_removed": True,
                "prior_series_hidden": True, "prior_layer_summary_hidden": True, "manual_rank_unchecked": True,
                "recalculation_message": "Inputs changed. Recalculate to evaluate the theorems."}
            or browser_check["status"] != "passed_local_browser_checks"
            or (browser_late["first_group_rank"], browser_late["combined_rank"],
                browser_late["quotient_dimension"], browser_late["degree"])
            != (late_case["first_rank"], late_case["rank"], late_case["quotient_dimension"], late_case["degree"])
            or browser_late["manual_first_rank_selected_on_preset"]
            or browser_late["after_layer_change"] != {"layer_offset": 5, "manual_first_rank_cleared": True,
                                                       "result": "Theorem 9.11 needs evidence"}
            or any(sha(ROOT / path) != digest for path, digest in browser_check["inputs_sha256"].items())):
        raise ValueError("Local browser acceptance inputs changed")
    return {"schema": "h1053-evidence-matrix-v1", "manuscript_statement_check": statement_path,
            "local_browser_check": browser_path,
            "expanded_compact_build_attempts": expanded_attempts_path, "compact_boundary_attempt": compact_boundary_path,
            "compact_boundary_allocator_attempt": allocator_path,
            "compact_boundary_split_replay": boundary_split_path,
            "historical_boundary_source_replay": historical_boundary_path,
            "independent_compact_source_build": independent_path,
            "compact_source_build_with_retained_boundary": retained_compact_path,
            **({"compact_fresh_source_build": fresh_compact_path} if fresh_roots else {}),
            "independent_challenges": challenge_path,
            "definition_dependency_comparison": definition_path,
            "comparison_coverage": comparison_coverage(declarations),
            "results": results, "declarations": declarations}


def comparison_coverage(declarations):
    targets = [row for row in declarations.values() if "comparison_targets" in row]
    six_mode_targets = [row for row in targets if row["comparator"]["state"] != "independent_pair_comparison"]
    pairs = set()
    for row in targets:
        proof_export = row["proof_export"]
        if proof_export["state"] == "paired_exports":
            receipt = json.loads((ROOT / "docs" / proof_export["evidence"]).read_bytes())
            exports = receipt.get("exports", receipt.get("theorem_1_1_exports"))
            pairs.add((exports["challenge"]["sha256"], exports["solution"]["sha256"]))
    return {
        "target_declarations": len(targets),
        "independent_challenges": sum("challenge_independence" in row for row in targets),
        "negative_controls": sum(row["negative_control"]["state"] == "lean_type_check" for row in targets),
        "paired_exports": sum(row["proof_export"]["state"] == "paired_exports" for row in targets),
        "distinct_export_pairs": len(pairs),
        "definition_closures": sum("definition_dependency_comparison" in row for row in targets),
        "sandboxed_comparator": sum(row["comparator"]["state"] in {"hosted_exports", "sandboxed_comparator"} for row in targets),
        "independent_leck_acceptances": sum("independent_leck_evidence" in row["kernel_replay"] for row in targets),
        "independent_pair_comparison": sum(row["comparator"]["state"] == "independent_pair_comparison" for row in targets),
        "at_least_one_full_kernel": sum(
            "independent_leck_evidence" in row["kernel_replay"]
            or any(exit_code == 0 for exit_code in row["kernel_replay"].get("kernels", {}).values())
            for row in targets
        ),
        "kernel_acceptances": {
            mode: sum(row["kernel_replay"].get("kernels", {}).get(mode) == 0 for row in targets)
            for mode in KERNEL_LABELS
        },
        "six_mode_route_acceptances": {
            mode: sum(row["kernel_replay"].get("kernels", {}).get(mode) == 0 for row in six_mode_targets)
            for mode in KERNEL_LABELS
        },
    }


def add_v55_native(docs, mixed, path):
    receipt, accepted = verify_v55_native(docs / path)
    if "proof_exports" in mixed:
        if mixed["proof_exports"] != receipt["exports"]:
            raise ValueError("Native replay differs from the archived V55 export pair")
    else:
        mixed["proof_exports"] = receipt["exports"]
        mixed["proof_export"] = check("paired_exports", path, "Exact Challenge and assembled V55 Solution")
    if "local-comparison" in accepted:
        previous = mixed["statement_comparison"]
        mixed["statement_comparison"] = check("native_comparison", path, "Exact types, definition bodies and allowed axioms")
        if previous_attempt := previous.get("previous_attempt"):
            mixed["statement_comparison"]["previous_attempt"] = previous_attempt
        elif previous["state"] == "native_comparison_resource_limit":
            mixed["statement_comparison"]["previous_attempt"] = previous["evidence"]
    if "definition-closure" in accepted:
        mixed["definition_dependency_comparison"] = check("definition_closure", path, "Exact definition dependency closures")
    native = accepted & KERNEL_LABELS.keys()
    state = "native_kernel_replay" if native == KERNEL_LABELS.keys() else "native_kernel_partial"
    mixed["kernel_replay"] = check(state, path, "Isolated native modes on the identical assembled V55 Solution")
    mixed["kernel_replay"]["kernels"] = dict.fromkeys(sorted(native), 0)


def add_sandboxed_runs(docs, declarations):
    root = docs / "verification/sandboxed-comparator"
    configs = {}
    for name, row in declarations.items():
        if "comparison_targets" in row:
            configs.setdefault(row["comparison_targets"]["config"], {})[name] = row
    seen = set()
    for input_path in sorted(root.glob("*/input.json")):
        raw = input_path.read_bytes()
        identity = json.loads(raw)
        config = identity["config"]
        targets = configs.get(config)
        if not targets or config in seen or any(row["comparator"]["state"] == "hosted_exports" for row in targets.values()):
            raise ValueError(f"Unknown, duplicate or already hosted Comparator configuration: {config}")
        seen.add(config)
        first = next(iter(targets.values()))
        wrappers = {row["comparison_targets"]["theorem"] for row in targets.values()}
        archive = input_path.parent.name + ".tar.gz"
        mode = identity["mode"]
        if mode != kernel_mode(config) and not (mode == "lean" and has_exact_native_kernels(
            list(targets.values()), identity["exports"]
        )):
            raise ValueError(f"Comparator mode lacks exact native checker evidence: {config}")
        if config == V55_CONFIG:
            commit = json.loads((docs / "verification/theorem-1-2-export-attempt-v1.json").read_bytes())["lean_commit"]
            receipt_option, receipt = "--v55-transfer", "transfer.json"
        else:
            native = first["proof_export"]["evidence"]
            receipt_path = docs / native
            native_data = json.loads(receipt_path.read_bytes())
            commit = commit_from_version(native_data["lean_version"])
            if identity["receipt_sha256"] != sha(receipt_path):
                raise ValueError(f"Comparator run refers to another native receipt: {config}")
            receipt_option, receipt = "--native-receipt", "docs/" + native
        command = ["python3", "-B", REPLAY, *replay_arguments(archive, receipt_option, receipt, mode, False)]
        runtime = identity["runtime"]
        if (runtime["platform"] != "linux" or runtime["verify_only"] is not False
                or "-linux-" not in runtime["lean_version"] or commit_from_version(runtime["lean_version"]) != commit
                or not runtime["python"] or not runtime["bubblewrap_version"]
                or runtime["inputs_sha256"] != {name: sha(ROOT / name) for name in RUNTIME_INPUTS}
                or any(not HEX.fullmatch(runtime[key]) for key in ("lean_sha256", "lake_sha256", "bubblewrap_sha256"))):
            raise ValueError(f"Comparator run uses a different runtime or input set: {config}")
        if (not ARCHIVE_NAME.fullmatch(archive) or identity["command"] != command or identity["mode"] != mode
                or not HEX.fullmatch(identity["archive_sha256"]) or not HEX.fullmatch(identity["receipt_sha256"])
                or len(identity["published"]) != len(targets) or set(identity["published"]) != targets.keys()
                or len(identity["wrappers"]) != len(wrappers) or set(identity["wrappers"]) != wrappers
                or any(row.get("proof_exports") != identity["exports"]
                       or row["comparison_targets"]["config_sha256"] != identity["config_sha256"] for row in targets.values())):
            raise ValueError(f"Comparator run uses different proof bytes or targets: {config}")
        input_sha = sha256(raw).hexdigest()
        accepted = None
        for record_path in sorted(input_path.parent.glob("attempt-*.json")):
            record = json.loads(record_path.read_bytes())
            log = record_path.with_suffix(".log")
            if (type(record["exit_code"]) is not int or record["input_sha256"] != input_sha or record["log_sha256"] != sha(log)
                    or record["status"] != terminal_status(identity, log, record["exit_code"], False)):
                raise ValueError(f"Comparator attempt differs from its log or exact inputs: {record_path}")
            if accepted is None and record["status"] == "sandboxed_comparator_accepted":
                accepted = record_path
        if accepted is not None:
            for row in targets.values():
                row["comparator"] = check("sandboxed_comparator", accepted.relative_to(docs).as_posix(),
                                          "Linux sandbox and exact theorem and definition checks on the paired exports")
                row["comparator"]["log"] = accepted.with_suffix(".log").relative_to(docs).as_posix()


def add_challenge_independence(docs, declarations, enhanced, path, archive, mixed_challenge):
    receipt = json.loads((docs / path).read_bytes())
    run = receipt["run"]
    folder = (docs / path).parent
    require_successful_evidence(run, folder)
    transcript = set((folder / run["log"]).read_text(encoding="utf-8-sig").splitlines())
    expected = {}
    for name in sorted(enhanced):
        row = declarations[name]
        group = row["comparison_targets"]["config"]
        expected.setdefault(group, {})[name] = row
    if (receipt["schema"] != "h1053-independent-challenges-v1"
            or receipt["archive_sha256"] != archive["sha256"]
            or receipt["manifest_sha256"] != archive["manifest_sha256"]
            or receipt["configurations"].keys() != expected.keys()):
        raise ValueError("The independent Challenges use different archive bytes or targets")
    for config, targets in expected.items():
        audit = receipt["configurations"][config]
        count = audit["source_files"]
        source = audit["challenge_source"]
        if (count < 1 or sha(ROOT / source) != audit["challenge_source_sha256"]
                or set(audit["excluded_published_proofs"]) != targets.keys()
                or set(audit["excluded_sources"]) != {row["source_locator"]["file"] for row in targets.values()}
                or set(audit["wrapper_declarations"]) != {row["comparison_targets"]["theorem"] for row in targets.values()}
                or f"PASS: {config}, {count} first-party files and no proof-source import" not in transcript
                or f"PASS: {config}, {len(targets)} exact wrappers and no named published proof" not in transcript):
            raise ValueError(f"Incomplete independent Challenge checks: {config}")
        for row in targets.values():
            target = row["comparison_targets"]
            proof = row.get("proof_exports", {}).get("challenge", mixed_challenge)
            if (audit["config_sha256"] != target["config_sha256"]
                    or Path(source).stem != target["challenge_module"]
                    or audit["wrapper_declarations"].get(target["theorem"]) not in {"thm", "axiom"}
                    or audit["challenge_export"] != {key: proof[key] for key in ("size_bytes", "sha256")}):
                raise ValueError(f"Independent Challenge refers to a different source or export: {config}")
            row["challenge_independence"] = check("independent_challenge", path)


def add_definition_dependencies(docs, declarations, enhanced, path):
    receipt = json.loads((docs / path).read_bytes())
    run = receipt["run"]
    folder = (docs / path).parent
    require_successful_evidence(run, folder)
    transcript = (folder / run["log"]).read_text()
    covered = set()
    if (receipt["schema"] != "h1053-definition-dependency-comparison-v1"
            or receipt["checker_sha256"] != run["inputs_sha256"]["scripts/compare-export-definition-closure.lean"]
            or "PASS: same definition, altered supporting value rejected" not in transcript):
        raise ValueError("Missing exact definition-dependency control")
    for pair, row in receipt["targets"].items():
        count = len(row["definition_targets"])
        names = set(row["declarations"])
        if (row["exit_code"] != 0 or not row["passed"] or not names or names & covered or not names <= enhanced
                or len(names) != len(row["declarations"])
                or f"PASS: {pair}, {count} definition closures" not in transcript):
            raise ValueError(f"Invalid exact definition comparison: {pair}")
        for name in names:
            entry = declarations[name]
            target = entry["comparison_targets"]
            if (target["config_sha256"] != row["config_sha256"] or target["theorem"] not in row["theorem_targets"]
                    or target["definitions"] != row["definition_targets"] or any(
                        entry["proof_exports"][key]["sha256"] != digest for key, digest in row["exports_sha256"].items())
                    or row["exports_sha256"].keys() != {"challenge", "solution"}):
                raise ValueError(f"Definition comparison uses different proofs or definitions: {name}")
            entry["definition_dependency_comparison"] = check(
                "definition_closure", path, f"Exact theorem type and dependency closure of {count} configured definitions in {pair}"
            )
        covered.update(names)
    if (covered != {name for name in enhanced if declarations[name]["proof_export"]["state"] == "paired_exports"}
            or enhanced - covered != set(receipt["unavailable_declarations"])):
        raise ValueError("Definition-dependency checks differ from the complete export pairs")


def comparison_targets(path, expected_sha256, target_names):
    source = (ROOT / path).read_bytes()
    config = json.loads(source)
    definitions = config["definition_names"]
    allowed = config["permitted_axioms"]
    if (sha256(source).hexdigest() != expected_sha256 or config["theorem_names"] != target_names
            or not target_names or len(set(target_names)) != len(target_names)
            or not definitions or len(set(definitions)) != len(definitions)
            or set(allowed) != AXIOMS or len(allowed) != len(AXIOMS)):
        raise ValueError(f"Different comparison targets or allowed axioms: {path}")
    shared = {"config": path, "config_sha256": expected_sha256,
              "challenge_module": config["challenge_module"], "solution_module": config["solution_module"],
              "definitions": definitions, "permitted_solution_axioms": allowed}
    return [{**shared, "theorem": name} for name in target_names]


def add_native_replay(docs, declarations, path):
    replay = json.loads((docs / path).read_bytes())
    complete = replay.get("result", "accepted") == "accepted"
    expected_exit = 0 if complete else 1
    require_evidence(replay["run"], docs / "verification", replay["inputs_sha256"], expected_exit)
    kernels = KERNEL_LABELS.keys()
    failures = {name: item for name, item in replay["kernels"].items() if item["exit_code"] != 0}
    if complete and failures:
        raise ValueError(f"Native replay has a nonzero kernel exit: {path}")
    if not complete and (replay["result"] != "partial" or set(failures) != {"con-leche", "con-ron"}
                         or any(item["exit_code"] != 3 or item.get("diagnostic", {}).get("kind") != "fuel_exhausted"
                                for item in failures.values())):
        raise ValueError(f"Native replay has an unsupported partial result: {path}")
    exports = replay["exports"]
    if (replay["schema"] != "h1053-native-proof-replay-v1"
            or replay["sandboxed_comparator"] != "not_run"
            or set(replay["kernels"]) != kernels
            or set(exports) != {"challenge", "solution"}
            or any(item["exit_code"] != 0 for item in (
                replay["local_comparison"], *exports.values()))
            or any(item["size_bytes"] <= 0 or len(item["sha256"]) != 64 for item in exports.values())
            or replay["resource_limits"]["peak_commit_mib"] > replay["resource_limits"]["memory_hard_cap_mib"]):
        raise ValueError(f"Incomplete or invalid native replay: {path}")
    boundary = replay.get("boundary_check")
    if boundary is not None:
        transcript = (docs / "verification" / replay["run"]["log"]).read_text(encoding="utf-8")
        if (boundary["exit_code"] != 0 or boundary["command"][-1] not in replay["inputs_sha256"]
                or not any(line.startswith("PASS: ") and " rejects " in line for line in transcript.splitlines())):
            raise ValueError(f"Native replay has an unverified negative control: {path}")
    config = replay["config"]
    if replay["local_comparison"]["command"][-1] != config:
        raise ValueError(f"The native comparison command used another configuration: {path}")
    targets = comparison_targets(config, replay["inputs_sha256"][config], replay["wrapper_declarations"])
    for name, target in zip(replay["published_declarations"], targets, strict=True):
        entry = declarations[name]
        if boundary is not None:
            entry["negative_control"] = check("lean_type_check", path, "Altered published type rejected")
        if "verified_closure" in replay:
            entry["lean_import"] = check("retained_objects", path, "Exact archived closure verified")
        entry["statement_comparison"] = check(
            "native_comparison", path, "Statement, definitions and allowed solution axioms"
        )
        entry["comparison_targets"] = target
        replay_state = "native_kernel_replay" if complete else "native_kernel_partial"
        replay_scope = ("Same retained-source Solution export in six modes" if complete else
                        "Four accepted modes and two exhausted reduction-fuel limits on the same export")
        entry["kernel_replay"] = check(replay_state, path, replay_scope)
        entry["proof_export"] = check("paired_exports", path, "Pinned Challenge and Solution exports")
        entry["proof_exports"] = {
            kind: {"sha256": item["sha256"], "size_bytes": item["size_bytes"]}
            for kind, item in exports.items()
        }
        entry["kernel_replay"]["kernels"] = {
            name: item["exit_code"] for name, item in sorted(replay["kernels"].items())
        }


def add_two_late_newer_kernels(docs, declarations):
    path = "verification/two-late-newer-kernels-v1.json"
    replay = json.loads((docs / path).read_bytes())
    require_successful_evidence(replay["run"], docs / "verification")
    config = replay["resource_limits"]
    if (replay["schema"] != "h1053-two-late-newer-kernels-v1"
            or replay["export_toolchain"] != "leanprover/lean4:v4.36.0"
            or "4.37.0-rc1" not in replay["checker_distribution"]
            or set(replay["checker_sha256"]) != {"con-leche.exe", "con-ron.exe"}
            or set(replay["targets"]) != {"two-late-v2", "two-late-mixed"}
            or config["cpu_hard_cap_percent"] != 50
            or not 0 < config["peak_commit_mib"] <= config["memory_hard_cap_mib"] <= 12288):
        raise ValueError("Invalid supplemental Windows replay metadata")
    for target, result in replay["targets"].items():
        original_name = target + "-native-proof-replay-v1.json"
        original_path = "verification/" + original_name
        original = json.loads((docs / original_path).read_bytes())
        if (result["baseline_receipt"] != original_name
                or "docs/" + original_path not in replay["run"]["inputs_sha256"]
                or result["published_declarations"] != original["published_declarations"]
                or set(result["checkers"]) != {"con-leche", "con-ron"}
                or any(result[kind + "_sha256"] != original["exports"][kind]["sha256"]
                       for kind in ("challenge", "solution"))
                or any(checker["exit_code"] != 0 or checker["command"] != [
                    kernel + ".exe", "--verified", "--jobs=1", "<solution.ndjson>"
                ] for kernel, checker in result["checkers"].items())):
            raise ValueError(f"Supplemental replay differs from the original pair: {target}")
        for name in result["published_declarations"]:
            original_check = declarations[name]["kernel_replay"]
            if original_check["state"] != "native_kernel_partial" or original_check["evidence"] != original_path:
                raise ValueError(f"Supplemental verdict has no matching partial replay: {name}")
            full = check("native_kernel_two_versions", path,
                         "Four Lean 4.36.0 modes and two Lean 4.37.0-rc1 verified checkers accepted the same Solution bytes")
            full["baseline"] = original_check
            full["kernels"] = {**original_check["kernels"], **dict.fromkeys(result["checkers"], 0)}
            declarations[name]["kernel_replay"] = full


def require_successful_evidence(run, log_folder, inputs=None):
    require_evidence(run, log_folder, inputs, 0)


def require_evidence(run, log_folder, inputs, expected_exit):
    if run["exit_code"] != expected_exit or sha(log_folder / run["log"]) != run["sha256"]:
        raise ValueError(f"Invalid evidence log: {run['log']}")
    for path, digest in (inputs if inputs is not None else run["inputs_sha256"]).items():
        if sha(ROOT / path) != digest:
            raise ValueError(f"Evidence input digest differs: {path}")


def load_calculation(docs, path, schema, result_key):
    receipt = json.loads((docs / path).read_bytes())
    run = receipt["run"]
    log_folder = (docs / path).parent
    require_successful_evidence(run, log_folder)
    if receipt["schema"] != schema or json.loads((log_folder / run["log"]).read_bytes()) != receipt[result_key]:
        raise ValueError(f"Arithmetic results differ from the replay log: {path}")
    return receipt[result_key]


def cell(checks, negative_control=False):
    displayed = []
    for item in checks:
        status = "Rejected" if negative_control and item["state"] == "lean_type_check" else STATE[item["state"]]
        if "evidence" in item:
            status = f"[{status}]({item['evidence']})"
        if status not in displayed:
            displayed.append(status)
    return "<br>".join(displayed)


def render(data):
    coverage = data["comparison_coverage"]
    total = coverage["target_declarations"]
    leck_evidence = next((row["kernel_replay"]["independent_leck_evidence"]
                          for row in data["declarations"].values()
                          if row.get("kernel_replay", {}).get("independent_leck_evidence")), None)
    native_route_total = total - coverage.get("independent_pair_comparison", 0)
    kernel_acceptances = ", ".join(
        f"{label} {coverage['six_mode_route_acceptances'][mode]}/{native_route_total}" for mode, label in KERNEL_LABELS.items()
    )
    lines = [
        "# Verification matrix",
        "",
        "This matrix covers all 32 numbered results and their 41 named declarations.",
        "Each declaration links to a checked Lean reader application.",
        "The [machine-readable matrix](verification/result-evidence-v1.json) retains",
        "declaration-level entries and the scope of each arithmetic replay.",
        "For the 15 comparison targets it also records the exact configuration hash,",
        "Challenge and Solution modules, wrapper name, definition list and permitted axioms.",
        "",
        f"[Independent Challenge checks]({data['independent_challenges']}) cover "
        f"{coverage['independent_challenges']}/{total} declarations. The Lean frontend",
        "checked transitive first-party imports, and each pinned export contains its",
        "configured wrapper without the corresponding published proof name.",
        f"Recorded comparisons cover {coverage['negative_controls']}/{total} negative controls, "
        f"{coverage['paired_exports']}/{total} targets with paired exports, "
        f"{coverage['definition_closures']}/{total} definition closures.",
        f"There are {coverage['distinct_export_pairs']} distinct Challenge/Solution export pairs. "
        "The shared-rank declaration of Theorem 9.11 and Corollary 9.12 share one pair.",
        f"The sandboxed Comparator route covers {coverage['sandboxed_comparator']}/{native_route_total} assigned targets.",
        f"The six-mode route records {sum(coverage['six_mode_route_acceptances'].values())} accepted target-mode combinations: {kernel_acceptances}.",
        *([
            f"Theorem 1.2 has a separate [independent Leck route]({leck_evidence}) "
            "with the exact paired comparison and a full kernel acceptance.",
            f"All {coverage['at_least_one_full_kernel']} comparison targets have complete kernel coverage through their assigned verification routes."
        ] if coverage.get("independent_leck_acceptances") else []),
        "",
        "The [definition-dependency check](verification/definition-dependency-comparison-v1.json)",
        "walks the configured definition bodies on 13 exact export pairs covering",
        "14 declarations. Its negative control rejects a changed supporting definition.",
        "The [two-edition text check](verification/manuscript-statement-text-v1.json)",
        "verified identical text in all 32 numbered environments and matched all 41",
        "Lean names to exact archived source lines.",
        "The [expanded compact build attempts](verification/compact-expanded-attempts-v1.json)",
        "record the Windows build commands, resource ceilings and allocation failures.",
        "The [synchronous boundary build](verification/compact-boundary-synchronous-v1.json)",
        "also reached its 24 GiB ceiling.",
        "The [allocator control](verification/compact-boundary-allocator-v1.json)",
        "records a further allocation failure on the same module under the configured 24 GiB limit.",
        "The [split boundary replay](verification/compact-boundary-split-v1.json)",
        "checks 18 rows, the original count definition and two theorem types with a derived proof.",
        "The [historical boundary source replay](verification/historical-boundary-source-replay-v1.json)",
        "compiled the exact boundary module and its ten project imports from the published archive.",
        "The [isolated compact build](verification/compact-independent-build-v1.json)",
        "compiled the 167 compact sources independent of the boundary module.",
        "The [compact continuation](verification/compact-retained-boundary-v1.json)",
        "records 208 fresh source builds, one retained boundary object, and successful",
        *(["axiom checks of all eight compact proof roots.",
           "The [fresh compact source build](verification/compact-fresh-source-build-v1.json)",
           "records all 209 freshly compiled project sources and all eight root axiom checks",
           "on the library built with the new boundary object."] if "compact_fresh_source_build" in data else
          ["axiom checks of all eight compact proof roots. Each of the eight declarations",
           "links this additional build in the machine-readable matrix."]),
        "The [40 retained-root imports](verification/retained-root-imports-v2.json) and",
        "the [direct V55 report](verification/theorem-1-2-live-axioms-v1.json) link fresh",
        "Lean axiom reports for all 41 declarations to their verified archived closures.",
        "The [local browser check](verification/browser-local-acceptance-v2.json)",
        "records the certified and conditional Explorer cases, certificate counts and proof-path locators.",
        "",
        "- **Guide** links to the prose correspondence and its statement locators.",
        "- **Pinned** refers to statement and Lean source identifiers in the published index.",
        "- **Recorded** refers to the Lean evidence reported by the original proof archive.",
        "- **Compact** records the source build of 184 local H1053 modules with a pinned",
        "  third-party cache. **Targeted** records the build of selected exact modules with",
        "  retained dependencies. **Retained objects** records an import with existing objects.",
        "- **Local consumer** links to the completed application from the separate Lake project.",
        "  **Compact application** uses freshly built compact proof objects.",
        "  **Git consumer** records an application from a public Git revision using retained objects.",
        "  **Archive application** links to a reader example using the restored proof project.",
        "- **Independent source and export** records the Challenge import and payload checks.",
        "- **Local type check** records a Lean type match and a rejected negative control.",
        "  **Rejected** links to the Lean test of a modified premise or statement.",
        "- **Checked definitions** links to the exact definition bodies and their dependencies.",
        "- **Hosted exports** links to the recorded comparison or kernel checks of an export.",
        "- **Paired exports** records both Challenge and Solution digests. **Challenge only**",
        "  records a completed Challenge export and an incomplete Solution export.",
        "- **Native export match** records the type, definitions and axiom comparison.",
        "  **Six native checks** ties all six modes to a single pinned Solution export.",
        "  **Exact pair comparison + Leck** identifies the separate verification route for Theorem 1.2.",
        "  **Partial native replay** records an incomplete set of accepted kernels.",
        "  **Lean default (sandboxed)** records the full stock Lean kernel acceptance",
        "  within the sandboxed Comparator on the identical Solution export.",
        "  **Six checks (two versions)** combines four Lean 4.36.0 modes with the pinned",
        "  Lean 4.37.0-rc1 con-leche and con-ron on the same Solution bytes.",
        "  The [assurance guide](ASSURANCE.md) gives the exact comparison and replay scope.",
        "- **Pending** marks a required comparison check without a successful receipt.",
        "  **Unlisted** indicates a check without a receipt listed here. Two entries in one cell",
        "  reflect different statuses across the declarations of that result.",
        "",
        "| Result | " + " | ".join(title for _, title in CHECKS) + " |",
        "| " + " | ".join(["---"] * (len(CHECKS) + 1)) + " |",
    ]
    for row in data["results"]:
        locator = row["checks"]["mathematical_correspondence"]["evidence"]
        anchor = locator.split("#", 1)[1]
        cells = [f'<a name="evidence-{anchor}"></a>[{row["label"]}]({locator})']
        for key, _ in CHECKS:
            if key in row["checks"]:
                checks = [row["checks"][key]]
            else:
                checks = []
                for name in row["declarations"]:
                    entry = data["declarations"][name]
                    evidence = entry.get(key, check("unlisted"))
                    if key in PENDING_COMPARISON_CHECKS and "comparison_targets" in entry and evidence["state"] == "unlisted":
                        evidence = check("pending")
                    checks.append(evidence)
            display = cell(checks, negative_control=key == "negative_control")
            if key == "arithmetic_certificate" and (bindings := checks[0].get("proof_bindings")):
                display += f"<br>[Rank directions and Lean bindings]({bindings})"
            if key == "arithmetic_certificate" and (basis := checks[0].get("grid_basis")):
                display += f"<br>[Grid basis and exact minors]({basis})"
            if key == "proof_export" and (inventory := checks[0].get("axiom_inventory")):
                display += f"<br>[Solution axiom inventory]({inventory['evidence']})"
            if key == "proof_export" and (boundary := checks[0].get("challenge_boundary")):
                display += f"<br>[Challenge interface and placeholder]({boundary})"
            if key == "proof_export" and (reproduction := checks[0].get("reconstruction_reproduction")):
                display += f"<br>[Exact reconstruction replay]({reproduction})"
            if key == "proof_export" and (inventory := checks[0].get("native_inventory")):
                display += f"<br>[Complete declaration inventory]({inventory})"
            if key == "kernel_replay":
                for evidence in checks:
                    for mode, path in evidence.get("mode_receipts", {}).items():
                        display += f"<br>[{KERNEL_LABELS[mode]} replay]({path})"
                    if (sandbox := evidence.get("sandboxed_default_evidence")) and sandbox != evidence.get("evidence"):
                        display += f"<br>[Sandboxed Lean default]({sandbox})"
                    if (leck := evidence.get("independent_leck_evidence")) and leck != evidence.get("evidence"):
                        display += f"<br>[Leck independent replay]({leck})"
            cells.append(display)
        lines.append("| " + " | ".join(cells) + " |")
    return "\n".join(lines) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Regenerate the public matrix files")
    args = parser.parse_args()
    data = catalogue()
    generated = {
        "docs/VERIFICATION.md": render(data),
        "docs/verification/result-evidence-v1.json": json.dumps(data, indent=2) + "\n",
    }
    for name, content in generated.items():
        path = ROOT / name
        if args.write:
            path.write_text(content, encoding="utf-8", newline="\n")
        elif path.read_text(encoding="utf-8") != content:
            raise SystemExit(f"{name} is out of sync. Run scripts/render_evidence.py --write.")
