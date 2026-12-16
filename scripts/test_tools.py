import hashlib
import json
import re
import stat
import tarfile
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

import restore
import verify
from check_git_consumer import PUBLISHED_REV, project_config
from replay_comparator import unpack_exports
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
        self.assertEqual(len(files), 184)
        compact = [n for n, d in roots.items() if d["file"] in files]
        self.assertEqual(len(compact), 4)
        self.assertTrue(any(name.endswith(".h1053QuadraticFull") for name in compact))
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
