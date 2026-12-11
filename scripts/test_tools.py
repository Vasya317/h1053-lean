import hashlib
import json
import stat
import tempfile
import unittest
import zipfile
from pathlib import Path
from unittest.mock import patch

import restore
import verify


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


if __name__ == "__main__":
    unittest.main()
