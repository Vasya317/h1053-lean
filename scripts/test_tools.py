import hashlib
import json
import re
import runpy
import stat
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
from replay_comparator import unpack_exports
from render_evidence import catalogue as evidence_catalogue, render as render_evidence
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
        self.assertEqual(mixed["comparator"]["state"], "unlisted")
        self.assertEqual((docs / "VERIFICATION.md").read_text(encoding="utf-8"), render_evidence(data))
        machine = docs / "verification" / "result-evidence-v1.json"
        self.assertEqual(json.loads(machine.read_bytes()), data)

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


if __name__ == "__main__":
    unittest.main()
