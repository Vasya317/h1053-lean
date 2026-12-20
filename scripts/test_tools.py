import hashlib
import json
import re
import runpy
import stat
import subprocess
import sys
import tarfile
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch
from xml.etree import ElementTree

import restore
import verify
from check_git_consumer import PUBLISHED_REV, project_config
from check_native_exports import KERNELS, replay as replay_native, verify_supplemental_receipt
from check_v55_native_receipt import (
    valid_memory_cap, verify_v55_comparison_attempt, verify_v55_definition_prefix, verify_v55_exports,
)
from check_v55_repaired_exports import (
    verify_v55_repaired_exports, verify_portable_reproduction,
    verify_repaired_axioms, verify_challenge_boundary, verify_repaired_definition_comparison, verify_full_inventory, verify_linux_preflight,
    verify_stock_monitor,
)
from repair_v55_solution_v2 import validate_rank_patch
from comparator_export import PRIMITIVES
from replay_comparator import replay_recorded, replay_v55_transfer, run_comparator, unpack_exports
from replay_comparator_batch import replay_runtime, terminal_status
from render_evidence import (
    add_sandboxed_runs, catalogue as evidence_catalogue, comparison_coverage, comparison_targets, render as render_evidence,
)
from render_result_index import render


class RestoreTests(unittest.TestCase):
    def test_bad_zip_entries_rejected(self):
        cases = [
            [("../outside", 0)],
            [("A/file", 0), ("a/File", 0)],
            [("file", 0), ("file/child", 0)],
            [("C:/absolute", 0)],
            [("Windows/NUL.txt", 0)],
            [("file", stat.S_IFLNK)],
        ]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "unsafe.zip"
            for entries in cases:
                with self.subTest(entries=entries):
                    with zipfile.ZipFile(path, "w") as archive:
                        for name, mode in entries:
                            info = zipfile.ZipInfo(name)
                            info.create_system = 3
                            info.external_attr = mode << 16
                            archive.writestr(info, "not safe")
                    with zipfile.ZipFile(path) as archive, self.assertRaises(ValueError):
                        list(restore.checked_members(archive))

    def test_split_recovery_and_mismatch(self):
        def metadata(data):
            return {"size": len(data), "sha256": hashlib.sha256(data).hexdigest()}

        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            parts = directory / "parts"
            parts.mkdir()
            target = directory / "output"
            spec = {"archive": {"name": "paper.zip", **metadata(b"foobar")},
                    "parts": [metadata(b"foo"), metadata(b"bar")]}
            (parts / "paper.zip.001").write_bytes(b"foo")
            (parts / "paper.zip.002").write_bytes(b"bad")
            with patch.object(restore, "RELEASE", spec):
                with self.assertRaisesRegex(ValueError, "Local part failed"):
                    restore.reconstruct(target, parts, 2)
                self.assertFalse((target / "paper.zip").exists())
                (parts / "paper.zip.002").write_bytes(b"bar")
                self.assertEqual(restore.reconstruct(target, parts, 2).read_bytes(), b"foobar")
                self.assertEqual(restore.reconstruct(target, None, 2).read_bytes(), b"foobar")

    def test_extraction_is_atomic_and_non_overwriting(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            archive = root / "clean.zip"
            with zipfile.ZipFile(archive, "w") as z:
                z.writestr("math/source.lean", "text")
            restore.unpack(archive, root / "out")
            self.assertEqual((root / "out/math/source.lean").read_text(), "text")
            with self.assertRaises(FileExistsError):
                restore.unpack(archive, root / "out")


class IndexTests(unittest.TestCase):
    def test_comparison_targets_bind_all_enhanced_declarations(self):
        evidence = evidence_catalogue()
        declarations = evidence["declarations"]
        rows = [entry["comparison_targets"] for entry in declarations.values() if "comparison_targets" in entry]
        self.assertEqual(len(rows), 15)
        self.assertEqual(len({entry["theorem"] for entry in rows}), 15)
        for row in rows:
            config = json.loads((verify.ROOT / row["config"]).read_bytes())
            self.assertEqual(row["config_sha256"], verify.sha(verify.ROOT / row["config"]))
            self.assertIn(row["theorem"], config["theorem_names"])
            self.assertEqual(row["definitions"], config["definition_names"])
            self.assertEqual(row["permitted_solution_axioms"], config["permitted_axioms"])
        historical = next(row for row in rows if row["config"] == "comparator.json")
        with self.assertRaisesRegex(ValueError, "Different comparison targets"):
            comparison_targets("comparator.json", historical["config_sha256"], ["unrelated.wrapper"])
        coverage = evidence["comparison_coverage"]
        self.assertEqual(coverage["target_declarations"], 15)
        self.assertEqual(coverage["independent_challenges"], 15)
        self.assertEqual(
            {name for name, row in declarations.items() if "challenge_independence" in row},
            {name for name, row in declarations.items() if "comparison_targets" in row},
        )
        self.assertEqual(coverage["negative_controls"], 15)
        theorem = "PublicationFormalization.H1053.h1053QuadraticFull"
        fixture = declarations[theorem].copy()
        self.assertEqual(fixture["kernel_replay"]["kernels"], dict.fromkeys(KERNELS, 0))
        fixture["kernel_replay"] = {"kernels": {**dict.fromkeys(KERNELS, 0), "nanoda": 1}}
        self.assertEqual(comparison_coverage({theorem: fixture})["kernel_acceptances"],
                         {**dict.fromkeys(KERNELS, 1), "nanoda": 0})
        fixture["comparator"] = {"state": "independent_pair_comparison"}
        fixture["kernel_replay"]["independent_leck_evidence"] = "leck.json"
        separate_route = comparison_coverage({theorem: fixture})
        self.assertEqual(separate_route["independent_pair_comparison"], 1)
        self.assertEqual(separate_route["at_least_one_full_kernel"], 1)
        self.assertEqual(separate_route["six_mode_route_acceptances"], dict.fromkeys(KERNELS, 0))

        pending = {key: {"state": "unlisted"}
                   for key in ("definition_dependency_comparison", "comparator", "kernel_replay")}
        evidence["declarations"] = {**declarations, theorem: {**fixture, **pending}}
        row = next(line for line in render_evidence(evidence).splitlines()
                   if 'name="evidence-theorem-11"' in line)
        self.assertEqual(row.count("Pending"), 3)

    def test_grid_witness_replays_and_rejects_changed_inputs(self):
        witness = verify.ROOT / "examples" / "witnesses"
        command = [sys.executable, "-B"]
        run = subprocess.run(command + [str(witness / "verify.py"), "--theorem", "9.10"],
                             check=True, capture_output=True)
        result = json.loads(run.stdout)["results"]["9.10"]
        self.assertEqual((result["first_rank"], result["rank"], result["quotient_dimension"]),
                         (16, 17, 53839))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "witnesses").mkdir()
            (root / "worked_ranks.py").write_bytes((witness.parent / "worked_ranks.py").read_bytes())
            for name in ("verify.py", "expected.json"):
                (root / "witnesses" / name).write_bytes((witness / name).read_bytes())
            original = (witness / "cases.json").read_bytes()
            altered = original.replace(b'"socle":88', b'"socle":89')
            self.assertNotEqual(altered, original)
            (root / "witnesses" / "cases.json").write_bytes(altered)
            failed = subprocess.run(command + [str(root / "witnesses" / "verify.py"), "--theorem", "9.10"],
                                    check=False, capture_output=True)
            self.assertNotEqual(failed.returncode, 0)
            self.assertIn(b"Witness input SHA-256 mismatch", failed.stderr)

    def test_grid_basis_certificate_rejects_a_changed_exact_minor(self):
        root = verify.ROOT
        receipt = root / "docs/verification/theorem-9-10-grid-basis-v1.json"
        script = root / "examples/witnesses/check_grid_regular_basis.py"
        args = [sys.executable, "-B", str(script), "--expected"]
        replay = subprocess.run([*args, str(receipt)], check=True, capture_output=True)
        outcome = json.loads(replay.stdout)
        self.assertEqual((outcome["first_minor_determinant"], outcome["joint_minor_determinant"]), (1, 2))
        with tempfile.TemporaryDirectory() as tmp:
            altered = Path(tmp) / receipt.name
            data = json.loads(receipt.read_bytes())
            data["result"]["joint_minor_determinant"] = 0
            altered.write_text(json.dumps(data), encoding="utf-8")
            failure = subprocess.run([*args, str(altered)], capture_output=True)
            self.assertNotEqual(failure.returncode, 0)
            self.assertIn(b"The pinned grid basis result differs", failure.stderr)

    def test_comparator_helpers_use_the_same_lean_primitives(self):
        comparison = (verify.ROOT / "scripts" / "compare-proof-exports.lean").read_text(encoding="utf-8")
        primitive_list = comparison.split("def primitives", 1)[1].split(" : Array String)", 1)[0]
        self.assertEqual(tuple(re.findall(r'"([^"]+)"', primitive_list)), PRIMITIVES)
        self.assertIn("Nat.div", PRIMITIVES)
        self.assertIn("Char", PRIMITIVES)

    def test_result_notes_link_to_the_exact_map_and_evidence_rows(self):
        docs = verify.ROOT / "docs"
        notes = (docs / "RESULT-NOTES.md").read_text(encoding="utf-8")
        rows = json.loads((docs / "numbered-results.json").read_bytes())["results"]
        result_map = render()
        matrix = render_evidence(evidence_catalogue())
        for row in rows:
            label = row["label"]
            slug = label.lower().replace(" ", "-").replace(".", "")
            with self.subTest(result=label):
                section = re.search(
                    rf"(?m)^### {re.escape(label)}\n([\s\S]*?)(?=^#{{2,3}} |\Z)", notes
                )
                self.assertIsNotNone(section)
                self.assertIn(f"(RESULTS.md#result-{slug})", section[1])
                self.assertIn(f"(VERIFICATION.md#evidence-{slug})", section[1])
                self.assertEqual(result_map.count(f'<a name="result-{slug}"></a>'), 1)
                self.assertEqual(matrix.count(f'<a name="evidence-{slug}"></a>'), 1)

    def test_evidence_keeps_archive_import_and_comparator_separate(self):
        docs = verify.ROOT / "docs"
        data = evidence_catalogue()
        self.assertEqual(len(data["results"]), 32)
        self.assertEqual(len(data["declarations"]), 41)
        mixed = data["declarations"]["PublicationFormalization.H1053.h1053MixedB9_manuscript"]
        self.assertEqual(mixed["archived_lean_evidence"]["state"], "archived")
        self.assertEqual(mixed["lean_import"]["state"], "retained_objects")
        comparator_receipt = docs / "verification/theorem-1-2-v55-repaired-linux-comparator-v1.json"
        if comparator_receipt.is_file():
            self.assertEqual(mixed["comparator"]["state"], "sandboxed_comparator")
            self.assertEqual(mixed["kernel_replay"]["kernels"]["lean-default"], 0)
            self.assertEqual(mixed["kernel_replay"]["sandboxed_default_evidence"],
                             "verification/theorem-1-2-v55-repaired-linux-comparator-v1.json")
            self.assertEqual(data["comparison_coverage"]["kernel_acceptances"]["lean-default"], 15)
        elif any((docs / path).is_file() for path in (
                "verification/theorem-1-2-v55-leck-full-replay-v1.json",
                "verification/theorem-1-2-v55-leck-partitioned-replay-v1.json")):
            self.assertEqual(mixed["comparator"]["state"], "independent_pair_comparison")
            self.assertEqual(data["comparison_coverage"]["independent_pair_comparison"], 1)
            self.assertEqual(data["comparison_coverage"]["at_least_one_full_kernel"], 15)
        else:
            self.assertEqual(mixed["comparator"]["state"], "unlisted")
        self.assertEqual(mixed["proof_export"]["state"], "paired_exports")
        self.assertEqual(mixed["statement_comparison"]["state"], "exported_wrapper_match")
        self.assertEqual(mixed["definition_dependency_comparison"]["state"], "definition_closure")
        self.assertEqual(data["comparison_coverage"]["paired_exports"], 15)
        self.assertEqual(data["comparison_coverage"]["distinct_export_pairs"], 14)
        self.assertEqual(data["comparison_coverage"]["definition_closures"], 15)
        self.assertEqual((docs / "VERIFICATION.md").read_text(encoding="utf-8"), render_evidence(data))
        machine = docs / "verification" / "result-evidence-v1.json"
        self.assertEqual(json.loads(machine.read_bytes()), data)

    def test_v55_definition_closure_rejects_a_different_solution_prefix(self):
        folder = verify.ROOT / "docs/verification"
        exports = verify_v55_exports(folder / "theorem-1-2-v55-exports-v1.json")["exports"]
        original = folder / "theorem-1-2-v55-definition-closure-v1.json"
        verify_v55_definition_prefix(original, exports)
        receipt = json.loads(original.read_bytes())
        receipt["prefix"]["sha256"] = "0" * 64
        with tempfile.TemporaryDirectory() as work:
            target = Path(work)
            (target / "logs").mkdir()
            for entry in (receipt["run"], receipt["type_comparison"]):
                (target / entry["log"]).write_bytes((folder / entry["log"]).read_bytes())
            modified = target / original.name
            modified.write_text(json.dumps(receipt), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "lacks exact input pins"):
                verify_v55_definition_prefix(modified, exports)

    def test_proof_path_edges_agree_with_the_archive_projection(self):
        docs = verify.ROOT / "docs"
        graph = json.loads((docs / "verification" / "proof-path-edges-v1.json").read_bytes())
        roots = verify.unique_roots(docs / "numbered-results.json")
        self.assertEqual(graph["named_declarations"], sorted(roots))
        self.assertEqual(graph["direction"], "dependent_to_dependency")
        release = json.loads((verify.ROOT / "release.json").read_bytes())
        self.assertEqual(graph["archive_sha256"].lower(), release["lean_sha256"])
        self.assertEqual(graph["edges"]["type"], [])
        diagram = (verify.ROOT / "PROOF-PATH.md").read_text(encoding="utf-8")
        edge_ids = re.findall(r"^  (\w+)(?:\[.*?\])? --> (\w+)", diagram, re.M)
        node_labels = dict(re.findall(r'(\w+)\["([^"]+)"\]', diagram))
        links = dict(re.findall(r"^\| (.+?) \| \[`([^\x60]+?)`\]", diagram, re.M))
        tokens = [(links[node_labels[source]], links[node_labels[target]]) for source, target in edge_ids]
        self.assertEqual(
            sorted(tokens),
            sorted((a.rsplit(".", 1)[-1], b.rsplit(".", 1)[-1]) for a, b in graph["edges"]["body"]),
        )

        page = (verify.ROOT / "tools/explorer/proof-path.html").read_text(encoding="utf-8")
        svg = ElementTree.fromstring(re.search(r"<svg .*?</svg>", page, re.S)[0])
        namespace = {"s": "http://www.w3.org/2000/svg"}
        actual_nodes = {node.attrib["id"]: node for node in svg.findall("s:a", namespace)}
        self.assertEqual(set(actual_nodes), {node for pair in edge_ids for node in pair})
        self.assertEqual(
            sorted((path.attrib["data-from"], path.attrib["data-to"])
                   for path in svg.findall("s:path[@data-from]", namespace)),
            sorted(edge_ids),
        )
        source_links = dict(re.findall(r"^\| (.+?) \| \[`[^\x60]+?`\]\(([^)]+)\)", diagram, re.M))
        for node_id, node in actual_nodes.items():
            self.assertEqual(node.findtext("s:text", namespaces=namespace), node_labels[node_id])
            self.assertEqual(
                node.attrib["href"],
                "https://github.com/Vasya317/h1053-lean/blob/main/" + source_links[node_labels[node_id]],
            )

    def test_editorial_guide_preserves_both_directions(self):
        docs = verify.ROOT / "docs"
        rows = json.loads((docs / "numbered-results.json").read_bytes())["results"]
        notes = (docs / "RESULT-NOTES.md").read_text(encoding="utf-8")
        self.assertEqual(re.findall(r"^### (.+)$", notes, re.M), [row["label"] for row in rows])
        rendered = render()
        self.assertEqual((docs / "RESULTS.md").read_text(encoding="utf-8"), rendered)
        reverse_rows = rendered.split("## Lean to paper\n", 1)[1]
        for row in rows:
            label = row["label"]
            reverse_link = f"[{label}](RESULT-NOTES.md#{label.lower().replace(' ', '-').replace('.', '')})"
            for entry in row["lean_declarations"]:
                name = entry["name"]
                reverse_row, = (
                    line for line in reverse_rows.splitlines() if line.startswith(f"| `{name}` |")
                )
                self.assertIn(reverse_link, reverse_row)
                self.assertIn("v0.1.2 p.", reverse_row)
                self.assertIn("v0.1.1 p.", reverse_row)
                self.assertIn("v0.1.0 p.", reverse_row)

    def test_selects_exact_mixed_theorem_only(self):
        index = verify.ROOT / "docs" / "numbered-results.json"
        roots = verify.result_roots(index, "Theorem 1.2")
        self.assertEqual(list(roots), ["PublicationFormalization.H1053.h1053MixedB9_manuscript"])
        self.assertTrue(next(iter(roots.values()))["file"].endswith("/F06MixedB9ManuscriptCheckedV55.lean"))
        with self.assertRaisesRegex(ValueError, "Unknown article result"):
            verify.result_roots(index, "1.2")

    def test_exact_counts_and_compact_coverage(self):
        docs = verify.ROOT / "docs"
        roots = verify.unique_roots(docs / "numbered-results.json")
        files = json.loads((docs / "compact-sources.json").read_bytes())["files"]
        self.assertEqual(len(files), 209)
        compact = [n for n, d in roots.items() if d["file"] in files]
        self.assertEqual(len(compact), 8)
        self.assertTrue(any(name.endswith(".h1053QuadraticFull") for name in compact))
        self.assertTrue(any(name.endswith(".h1053SmallMixedExampleR3") for name in compact))
        self.assertTrue(any(name.endswith(".h1053MonomialVariableB_T1") for name in compact))
        self.assertTrue(any(name.endswith(".h1053SmallGeneralFactors_manuscript") for name in compact))
        self.assertTrue(any(name.endswith(".h1053GeometricallyPrimeWindow_manuscript") for name in compact))
        self.assertFalse(any(name.endswith(".h1053MixedB9_manuscript") for name in compact))
        annotations = [json.loads(line) for line in (docs / "literature-links.jsonl").read_text().splitlines()]
        self.assertEqual(len(annotations), 32)
        self.assertEqual({end["location"]["declaration"] for a in annotations for end in a["object"]},
                         set(roots))


class ConsumerTests(unittest.TestCase):
    def test_downstream_requires_pinned_git_not_path(self):
        config = project_config(PUBLISHED_REV)
        self.assertIn(f'rev = "{PUBLISHED_REV}"'.encode(), config)
        self.assertIn(b'github.com/Vasya317/h1053-lean.git', config)
        self.assertNotIn(b'path = ', config)
        smoke = project_config(PUBLISHED_REV, smoke=True)
        self.assertIn(b'defaultTargets = ["SmokeH1053"]', smoke)
        self.assertNotIn(b'ImportH1053', smoke)
        with self.assertRaisesRegex(ValueError, "full, lowercase Git SHA"):
            project_config("main")


class WorkedRanksTests(unittest.TestCase):
    def test_published_worked_cases(self):
        examples = runpy.run_path(str(verify.ROOT / "examples" / "worked_ranks.py"))
        self.assertEqual(examples["quadratic_base"](), ([0, 0, 0, 1, 5, 1], [1, 5, 10, 9, 0, 0]))
        self.assertEqual(
            examples["linear_block_margins"](),
            [(4, 4, 2), (5, 14, 6), (6, 32, 16), (7, 60, 35), (8, 98, 72), (9, 150, 126)],
        )
        self.assertEqual(
            examples["width_four"](),
            ([0, 0, 0, 0, 0, 1, 4, 6, 3, 1], [1, 3, 6, 10, 12, 11, 6, 0, 0, 0]),
        )
        self.assertEqual(examples["variable_bound"](), ([False, True], [42103, 8814, 1310, -1540], 58))
        self.assertEqual(examples["prime_window"](), ([0, 0, 0, 1, 3, 1], [1, 3, 5, 4, 0, 0]))
        self.assertEqual(
            examples["one_relation"](),
            ([0, 0, 0, 0, 0, 0, 1, 4, 6, 3, 1], [1, 3, 6, 9, 12, 13, 11, 5, 0, 0, 0]),
        )
        self.assertEqual(examples["early_relation_dimensions"](), ([(3, 16, 19), (4, 5, 50), (5, 1, 96)], (20, 15)))
        self.assertEqual(examples["two_step_profile"](), (87, [3, 48, 408]))
        self.assertEqual(examples["three_step_profile"](), (181, [0, 0, 0, 0, 0, 3, 63, 693, 5313]))
        self.assertEqual(examples["regular_window_profile"](), (True, 54, [2, 20, 110]))
        self.assertEqual(examples["stable_points"](), (81, [16, 136, 816, 3873, 15456, 53856]))
        self.assertEqual(
            examples["conditional_ranks"](),
            (42504, [(4, 49588, 3539), (5, 51359, 1768), (6, 53127, 0)]),
        )


class ReplayTests(unittest.TestCase):
    def test_v55_comparison_attempt_rejects_a_substituted_resource_peak(self):
        folder = verify.ROOT / "docs/verification"
        exports = verify_v55_exports(folder / "theorem-1-2-v55-exports-v1.json")["exports"]
        source = folder / "theorem-1-2-v55-comparison-attempt-v1.json"
        verify_v55_comparison_attempt(source, exports)
        receipt = json.loads(source.read_bytes())
        with tempfile.TemporaryDirectory() as output:
            path = Path(output) / source.name
            log = path.parent / receipt["step"]["log"]
            log.parent.mkdir()
            log.write_bytes((folder / receipt["step"]["log"]).read_bytes())
            receipt["step"]["resource_usage"]["peak_commit_mib"] += 1
            path.write_text(json.dumps(receipt), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "does not substantiate its allocation failure"):
                verify_v55_comparison_attempt(path, exports)

    def test_v55_export_receipt_requires_the_original_transfer_and_member_verdicts(self):
        source = verify.ROOT / "docs/verification/theorem-1-2-v55-exports-v1.json"
        receipt = json.loads(source.read_bytes())
        self.assertEqual(verify_v55_exports(source)["exports"], receipt["exports"])
        with tempfile.TemporaryDirectory() as output:
            path = Path(output) / source.name
            log = path.parent / receipt["verification"]["log"]
            log.parent.mkdir()
            trace = (source.parent / receipt["verification"]["log"]).read_bytes()
            log.write_bytes(trace.replace(b"PASS: solution.ndjson SHA-256", b"SKIP: solution.ndjson SHA-256"))
            receipt["verification"]["sha256"] = hashlib.sha256(log.read_bytes()).hexdigest()
            path.write_text(json.dumps(receipt), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "does not attest both exact proof members"):
                verify_v55_exports(path)

    def test_v55_adaptive_memory_binds_the_budget_and_peaks_to_the_transcript(self):
        gib = 1024 ** 3
        snapshot = {"limit_percent": 70, "reserve_mib": 4096, "total_physical_bytes": 64 * gib,
                    "available_physical_bytes": 52 * gib, "available_commit_bytes": 39 * gib}
        usage = {"memory_cap_mib": 35840, "peak_working_set_mib": 29500.0,
                 "peak_commit_mib": 30900.0, "adaptive_memory": snapshot}
        trace = (
            f"H1053 adaptive memory: {json.dumps(snapshot)}\n"
            "Windows hard caps active: CPU 50%, committed job memory 35840 MiB\n"
            "Peak sampled working-set sum: 29500.0 MiB; Windows job memory peak counter: 30900.0 MiB\n"
        )
        self.assertTrue(valid_memory_cap(usage, trace))
        self.assertFalse(valid_memory_cap(dict(usage, memory_cap_mib=35841), trace))
        self.assertFalse(valid_memory_cap(dict(usage, peak_commit_mib=30901.0), trace))
        self.assertFalse(valid_memory_cap(usage, trace + "Job working sets reached the 35840 MiB ceiling\n"))
        self.assertFalse(valid_memory_cap({"memory_cap_mib": 24576}, trace))
        self.assertTrue(valid_memory_cap({"memory_cap_mib": 24576}, ""))

    def test_matrix_requires_the_exact_sandboxed_attempt(self):
        catalogue = evidence_catalogue()
        config = "comparator/theorem-9-2.json"
        (name, row), = [(name, row) for name, row in catalogue["declarations"].items()
                        if row.get("comparison_targets", {}).get("config") == config]
        native = row["proof_export"]["evidence"]
        native_bytes = (verify.ROOT / "docs" / native).read_bytes()
        runtime = replay_runtime(True)
        version = json.loads(native_bytes)["lean_version"]
        runtime.update(platform="linux", verify_only=False, bubblewrap_version="synthetic test fixture",
                       lean_version=version.replace("x86_64-w64-windows-gnu", "x86_64-unknown-linux-gnu"), lean_sha256="1" * 64,
                       lake_sha256="2" * 64, bubblewrap_sha256="3" * 64)
        bundle = "h1053-test-fixture-proof-exports.tar.gz"
        target = row["comparison_targets"]
        identity = {"config": config, "config_sha256": target["config_sha256"], "published": [name],
                    "wrappers": [target["theorem"]], "exports": row["proof_exports"], "mode": "paranoid",
                    "runtime": runtime, "archive_sha256": "4" * 64,
                    "receipt_sha256": hashlib.sha256(native_bytes).hexdigest(),
                    "command": ["python3", "-B", "scripts/replay_comparator.py", bundle, "--native-receipt",
                                "docs/" + native, "--kernel-mode", "paranoid"]}
        with tempfile.TemporaryDirectory() as tmp:
            docs = Path(tmp)
            (docs / native).parent.mkdir(parents=True)
            (docs / native).write_bytes(native_bytes)
            output = docs / "verification/sandboxed-comparator" / bundle.removesuffix(".tar.gz")
            output.mkdir(parents=True)
            input_path = output / "input.json"
            input_path.write_text(json.dumps(identity), encoding="utf-8")
            log = output / "attempt-001.log"
            lines = [f"PASS: {key}.ndjson SHA-256, {proof['size_bytes']} bytes" for key, proof in identity["exports"].items()]
            lines.append(f"PASS: 1 theorem types and {len(target['definitions'])} definition dependency closures")
            log.write_text("\n".join(lines) + "\n", encoding="utf-8")
            record = output / "attempt-001.json"
            receipt = {"status": "sandboxed_comparator_accepted", "exit_code": 0,
                       "input_sha256": verify.sha(input_path), "log_sha256": verify.sha(log)}
            record.write_text(json.dumps(receipt), encoding="utf-8")
            declarations = {name: row}
            with self.assertRaisesRegex(ValueError, "exact inputs"):
                add_sandboxed_runs(docs, declarations)
            with log.open("a", encoding="utf-8") as stream:
                stream.write("PASS: sandboxed Comparator\n")
            receipt["log_sha256"] = verify.sha(log)
            record.write_text(json.dumps(receipt), encoding="utf-8")
            runtime["verify_only"] = True
            input_path.write_text(json.dumps(identity), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "different runtime"):
                add_sandboxed_runs(docs, declarations)
            runtime["verify_only"] = False
            exact = identity["exports"]
            identity["exports"] = {**exact, "solution": {**exact["solution"], "sha256": "0" * 64}}
            input_path.write_text(json.dumps(identity), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "different proof bytes"):
                add_sandboxed_runs(docs, declarations)
            identity["exports"] = exact
            input_path.write_text(json.dumps(identity), encoding="utf-8")
            add_sandboxed_runs(docs, declarations)
            self.assertEqual(row["comparator"]["evidence"], record.relative_to(docs).as_posix())
            self.assertEqual(row["comparator"]["log"], log.relative_to(docs).as_posix())
            self.assertEqual(comparison_coverage(declarations)["sandboxed_comparator"], 1)
            identity["mode"] = identity["command"][-1] = "lean"
            input_path.write_text(json.dumps(identity), encoding="utf-8")
            receipt["input_sha256"] = verify.sha(input_path)
            record.write_text(json.dumps(receipt), encoding="utf-8")
            kernel_status = row["kernel_replay"]["kernels"]
            removed = kernel_status.pop("nanoda")
            with self.assertRaisesRegex(ValueError, "lacks exact native checker evidence"):
                add_sandboxed_runs(docs, declarations)
            kernel_status["nanoda"] = removed
            add_sandboxed_runs(docs, declarations)
            self.assertEqual(row["comparator"]["evidence"], record.relative_to(docs).as_posix())

    def test_batch_verdict_requires_both_comparator_and_definition_checks(self):
        config = "comparator/theorem-6-3.json"
        cfg = json.loads((verify.ROOT / config).read_bytes())
        job = {"config": config, "exports": {"challenge": {"size_bytes": 9}, "solution": {"size_bytes": 8}}}
        members = "PASS: challenge.ndjson SHA-256, 9 bytes\nPASS: solution.ndjson SHA-256, 8 bytes\n"
        strict = (f"PASS: {len(cfg['theorem_names'])} theorem types and "
                  f"{len(cfg['definition_names'])} definition dependency closures\n")
        with tempfile.TemporaryDirectory() as tmp:
            log = Path(tmp) / "attempt.log"
            log.write_text(members + "PASS: sandboxed Comparator\n", encoding="utf-8")
            self.assertEqual(terminal_status(job, log, 0, False), "unaccepted")
            log.write_text(members + strict, encoding="utf-8")
            self.assertEqual(terminal_status(job, log, 0, False), "unaccepted")
            log.write_text(members + "PASS: sandboxed Comparator\n" + strict, encoding="utf-8")
            self.assertEqual(terminal_status(job, log, 1, False), "unaccepted")
            self.assertEqual(terminal_status(job, log, 0, False), "sandboxed_comparator_accepted")
            self.assertEqual(terminal_status(job, log, 0, True), "bytes_verified")

    def test_v55_transfer_pins_the_original_challenge_before_comparator(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "docs/verification/theorem-1-2-export-attempt-v1.json"
            path.parent.mkdir(parents=True)
            config = "comparator/archived/mixed-b9.json"
            config_path = root / config
            config_path.parent.mkdir(parents=True)
            config_path.write_text(json.dumps({"theorem_names": ["companion"]}), encoding="utf-8")
            bundle = root / "proof.tar.gz"
            exports = {}
            with tarfile.open(bundle, "w:gz") as archive:
                for kind in ("challenge", "solution"):
                    member = root / f"{kind}.ndjson"
                    data = kind.encode()
                    member.write_bytes(data)
                    archive.add(member, arcname=member.name)
                    exports[kind] = {"size_bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
            path.write_text(json.dumps({"comparison_target": "companion", "lean_commit": "1" * 40,
                                        "export": {"challenge": exports["challenge"]},
                                        "inputs_sha256": {config: verify.sha(config_path)}}), encoding="utf-8")
            receipt = root / "transfer.json"
            row = {"schema": "h1053-v55-proof-transfer-v1", "original_attempt_sha256": verify.sha(path),
                   "sandboxed_comparator": "not_run", "exports": exports,
                   "archive": {"bytes": bundle.stat().st_size, "sha256": verify.sha(bundle)}}
            receipt.write_text(json.dumps(row), encoding="utf-8")
            with patch("replay_comparator.ROOT", root):
                replay_v55_transfer(bundle, receipt, verify_only=True)
                with patch("replay_comparator.require_sandbox"), patch("replay_comparator.run_comparator") as run:
                    replay_v55_transfer(bundle, receipt, verify_only=False)
                    self.assertTrue(run.call_args.kwargs["strict_definitions"])
                    self.assertEqual(run.call_args.kwargs["expected_commit"], "1" * 40)
                    exports["challenge"] = exports["solution"]
                    receipt.write_text(json.dumps(row), encoding="utf-8")
                    with self.assertRaisesRegex(ValueError, "original Challenge or wrapper"):
                        replay_v55_transfer(bundle, receipt, verify_only=False)
                    run.assert_called_once()

    def test_supplemental_modes_bind_to_the_exact_baseline(self):
        root = verify.ROOT / "docs" / "verification"
        baseline_path = root / "two-late-v2-native-proof-replay-v1.json"
        supplemental_path = root / "two-late-newer-kernels-v1.json"
        baseline = json.loads(baseline_path.read_bytes())
        supplemental, checkers = verify_supplemental_receipt(baseline_path, baseline, supplemental_path)
        self.assertEqual(set(checkers), {"con-leche", "con-ron"})
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary)
            log = path / supplemental["run"]["log"]
            log.parent.mkdir()
            log.write_bytes((root / supplemental["run"]["log"]).read_bytes())
            supplemental["targets"]["two-late-v2"]["solution_sha256"] = "0" * 64
            altered = path / supplemental_path.name
            altered.write_text(json.dumps(supplemental), encoding="utf-8")
            with self.assertRaisesRegex(ValueError, "same declarations, exports and failed modes"):
                verify_supplemental_receipt(baseline_path, baseline, altered)

    def test_native_replay_selects_the_correct_checker_distribution(self):
        root = verify.ROOT / "docs" / "verification"
        baseline_path = root / "two-late-mixed-native-proof-replay-v1.json"
        baseline = json.loads(baseline_path.read_bytes())
        _, checkers = verify_supplemental_receipt(baseline_path, baseline, root / "two-late-newer-kernels-v1.json")
        base_bin, alternate = Path("baseline"), Path("supplemental")
        exports = {kind + ".ndjson": record["sha256"] for kind, record in baseline["exports"].items()}

        def accepted(args, **kwargs):
            output = f"{args[0].stem}: accepted 2 declarations (--verified)\n" if args[0].parent == alternate else ""
            return subprocess.CompletedProcess(args, 0, stdout=output)

        with (
            patch("check_native_exports.verify_native_inputs"),
            patch("check_native_exports.sha", side_effect=lambda path: exports[path.name]),
            patch("check_native_exports.subprocess.run", side_effect=accepted) as execute,
        ):
            self.assertEqual(replay_native(baseline, Path("exports"), base_bin, (alternate, checkers)), 0)
        calls = [call.args[0] for call in execute.call_args_list]
        self.assertEqual(len(calls), 1 + len(KERNELS))
        self.assertTrue(all(call[0].parent == base_bin for call in calls[:-2]))
        for call, mode in zip(calls[-2:], ("con-leche", "con-ron"), strict=True):
            self.assertEqual(call, [alternate / (mode + ".exe"), "--verified", "--jobs=1",
                                    str(Path("exports") / "solution.ndjson")])
        with (
            patch("check_native_exports.verify_native_inputs"),
            patch("check_native_exports.sha", side_effect=lambda path: exports[path.name]),
            patch("check_native_exports.subprocess.run",
                  side_effect=lambda args, **options: subprocess.CompletedProcess(args, 0, stdout="skipped\n")),
            self.assertRaisesRegex(ValueError, "verified acceptance was absent"),
        ):
            replay_native(baseline, Path("exports"), base_bin, (alternate, checkers))

    def test_recorded_bundle_checks_exact_bytes_before_comparator(self):
        receipt = json.loads((verify.ROOT / "docs/verification/theorem-9-2-native-proof-replay-v1.json").read_bytes())
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            receipt_path = root / "receipt.json"
            bundle = root / "proof.tar.gz"
            with tarfile.open(bundle, "w:gz") as archive:
                for kind in ("challenge", "solution"):
                    member = root / f"{kind}.ndjson"
                    data = kind.encode()
                    member.write_bytes(data)
                    archive.add(member, arcname=member.name)
                    receipt["exports"][kind] = {"size_bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
            receipt_path.write_text(json.dumps(receipt), encoding="utf-8")

            def inspect(directory, config, **options):
                self.assertEqual(config, receipt["config"])
                self.assertFalse(options["paranoid"])
                self.assertTrue(options["strict_definitions"])
                self.assertEqual((directory / "solution.ndjson").read_bytes(), b"solution")

            with patch("replay_comparator.tempfile.TemporaryDirectory", side_effect=AssertionError("Unexpected extraction")):
                replay_recorded(bundle, receipt_path, verify_only=True)

            with (patch("replay_comparator.require_sandbox"),
                  patch("replay_comparator.run_comparator", side_effect=inspect) as comparator):
                replay_recorded(bundle, receipt_path, verify_only=False, paranoid=False)
                comparator.assert_called_once()
                receipt["exports"]["solution"]["sha256"] = "0" * 64
                receipt_path.write_text(json.dumps(receipt), encoding="utf-8")
                with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                    replay_recorded(bundle, receipt_path, verify_only=False)
                comparator.assert_called_once()

    def test_comparator_modes_use_the_same_resolved_sandbox_and_toolchain(self):
        commit = "1" * 40
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()
            sandbox = root / "bwrap"
            sandbox.touch()
            for paranoid in (True, False):
                with (
                    self.subTest(paranoid=paranoid),
                    patch("replay_comparator.shutil.which", return_value=str(sandbox)),
                    patch("replay_comparator.subprocess.check_output", side_effect=[str(root), f"Lean (commit {commit})"]),
                    patch("replay_comparator.subprocess.run") as run,
                ):
                    run_comparator(root, "comparator.json", paranoid=paranoid, expected_commit=commit,
                                   strict_definitions=not paranoid)
                    comparator, definition_check = run.call_args_list
                    args = comparator.args[0]
                    self.assertEqual(args[0], root / "bin/lake")
                    self.assertEqual(comparator.kwargs["env"]["COMPARATOR_BWRAP"], str(sandbox))
                    self.assertEqual("--paranoid" in args, paranoid)
                    self.assertEqual(args[args.index("--challenge-from-export") + 1], str(root / "challenge.ndjson"))
                    self.assertEqual(args[args.index("--solution-from-export") + 1], str(root / "solution.ndjson"))
                    self.assertEqual(definition_check.args[0][0], root / "bin/lean")
                    expected = ("scripts/compare-proof-exports.lean" if paranoid
                                else "scripts/compare-export-definition-closure.lean")
                    self.assertIn(expected, definition_check.args[0])
                    self.assertIn("--trust=0", definition_check.args[0])

    def test_exact_members_and_digests(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bundle = root / "proof.tar.gz"
            expected = {}
            with tarfile.open(bundle, "w:gz") as archive:
                for kind in ("challenge", "solution"):
                    member = root / f"{kind}.ndjson"
                    data = kind.encode()
                    member.write_bytes(data)
                    archive.add(member, arcname=member.name)
                    expected[kind] = {"size_bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
            verified = root / "verified"
            verified.mkdir()
            unpack_exports(bundle, verified, expected)
            self.assertEqual((verified / "solution.ndjson").read_bytes(), b"solution")
            with self.assertRaisesRegex(ValueError, "member set"):
                unpack_exports(bundle, verified, {"solution": expected["solution"]})
            expected["challenge"]["sha256"] = "0" * 64
            other = root / "other"
            other.mkdir()
            with self.assertRaisesRegex(ValueError, "SHA-256 mismatch"):
                unpack_exports(bundle, other, expected)

    def test_streaming_verification_rejects_an_extra_archive_entry(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            bundle = root / "proof.tar.gz"
            expected = {}
            with tarfile.open(bundle, "w:gz") as archive:
                for kind in ("challenge", "solution"):
                    member = root / f"{kind}.ndjson"
                    data = kind.encode()
                    member.write_bytes(data)
                    archive.add(member, arcname=member.name)
                    expected[kind] = {"size_bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}
                archive.add(member, arcname=member.name)
            with self.assertRaisesRegex(ValueError, "member set"):
                unpack_exports(bundle, None, expected)


class RestoredV55Tests(unittest.TestCase):
    def test_exact_stock_monitor_preparation(self):
        directory = verify.ROOT / "docs/verification"
        transfer = verify_v55_repaired_exports(directory / "theorem-1-2-v55-repaired-exports-v2.json")
        seed = verify_linux_preflight(directory / "theorem-1-2-v55-repaired-linux-preflight-v1.json", transfer)
        path = directory / "theorem-1-2-v55-stock-monitor-preflight-v1.json"
        prepared = json.loads(path.read_bytes())
        log = directory / "logs/theorem-1-2-v55-stock-monitor-smoke-v1.log"
        monitor = {**prepared, "preflight_sha256": verify.sha(path),
                   "smoke_transcript": {"log": "logs/" + log.name, "sha256": verify.sha(log)}}
        original_seed = seed["preflight"]["replay_seed_sha256"]
        self.assertEqual(verify_stock_monitor(path, monitor, original_seed, transfer), prepared["monitored_seed_sha256"])
        for field in ("expected_additions", "checker_sha256", "monitored_seed_sha256"):
            with self.subTest(field=field), self.assertRaises(ValueError):
                verify_stock_monitor(path, {**monitor, field: 0}, original_seed, transfer)
        with self.assertRaises(ValueError):
            verify_stock_monitor(path, {**monitor, "smoke_transcript": {**monitor["smoke_transcript"], "sha256": "0"*64}},
                                 original_seed, transfer)

    def test_exact_restoration_and_negative_patch_controls(self):
        directory = verify.ROOT / "docs/verification"
        first_path = directory / "theorem-1-2-v55-repaired-exports-v1.json"
        final_path = directory / "theorem-1-2-v55-repaired-exports-v2.json"
        first = json.loads(first_path.read_bytes())
        final = json.loads(final_path.read_bytes())
        transfer = verify_v55_repaired_exports(final_path)
        verify_portable_reproduction(directory / "theorem-1-2-v55-portable-repair-reproduction-v2.json", transfer)
        self.assertEqual(set(verify_repaired_axioms(directory / "theorem-1-2-v55-repaired-solution-axioms-v2.json", transfer)),
                         {"propext", "Classical.choice", "Quot.sound"})
        challenge = verify_challenge_boundary(directory / "theorem-1-2-v55-challenge-boundary-v1.json", transfer)
        self.assertEqual(challenge["declaration_inventory"]["expected_con_final_count"], 8165)
        self.assertEqual(challenge["placeholder_references"][0]["field"], "value")
        verify_repaired_definition_comparison(directory / "theorem-1-2-v55-repaired-definition-closure-v2.json", transfer)
        inventory = verify_full_inventory(directory / "theorem-1-2-v55-full-native-inventory-v1.json", transfer)
        self.assertEqual(inventory["expected_con_final_count"], 2787559)
        self.assertEqual(inventory["expected_lean4lean_final_count"], 2787556)
        self.assertEqual(inventory["expected_nanoda_final_count"], 2789555)
        verify_linux_preflight(directory / "theorem-1-2-v55-repaired-linux-preflight-v1.json", transfer)
        changed = json.loads(json.dumps(final))
        changed["replaced_theorems"][0]["repaired"]["thm"]["type"] += 1
        with self.assertRaisesRegex(ValueError, "signature"):
            validate_rank_patch(first, changed)
        changed = json.loads(json.dumps(final))
        changed["new_expressions"][0]["app"]["arg"] = final["repaired_next_expression_id"]
        with self.assertRaisesRegex(ValueError, "invalid expression"):
            validate_rank_patch(first, changed)
        changed = json.loads(json.dumps(final))
        changed["predecessor_solution"]["sha256"] = "0" * 64
        with self.assertRaisesRegex(ValueError, "different exports"):
            validate_rank_patch(first, changed)


if __name__ == "__main__":
    unittest.main()
