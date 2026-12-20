"""Small deterministic adversarial controls for the partition verifier."""
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import check_leck_partitioned_trace as check


class PartitionTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.directory = Path(self.temp.name)
        self.prefix = self.directory / "prefix.log"
        self.ids = self.directory / "ids.txt"
        self.roster = self.directory / "roster.json"
        self.trace = self.directory / "selected.log"
        context = patch.multiple(check, EXPECTED=6, CHUNK=3)
        context.start()
        self.addCleanup(context.stop)
        self.prefix.write_bytes(b"#0 a\n#1 b\n#3 d\n#4 e\n")
        self.ids.write_bytes(b"1\n2\n4\n5\n")
        self.selected = {1, 2, 4, 5}
        self.row = {
            "expected_groups": 6, "old_chunk_size": 3, "old_workers": 28,
            "ordered_solution_sha256": check.ORDERED,
            "original_stock_binary_sha256": check.STOCK_BINARY,
            "trace_prefix_sha256": check.sha(self.prefix),
            "trace_unique_starts": 4, "trace_prefix_bytes": self.prefix.stat().st_size,
            "proven_groups": 2,
            "original_completed_bitmap_sha256": hashlib.sha256(bytes([1,0,0,1,0,0])).hexdigest(),
            "selected_groups_sha256": check.sha(self.ids),
            "selected_groups": 4,
        }
        self.roster.write_text(json.dumps(self.row), encoding="utf-8")
        self.valid = b"#1 b\n#2 c\n+2 c\n+1 b\n#4 e\n+4 e\n#5 f\n+5 f\nchecked 4 selected groups of 6 in 1.0s\n"

    def test_exact_complement_and_selected_trace(self):
        _, ids = check.verify_prefix(self.roster, self.prefix, self.ids)
        self.assertEqual(ids, self.selected)
        self.trace.write_bytes(self.valid)
        self.assertEqual(check.verify_selected_trace(self.trace, ids), check.sha(self.trace))

    def test_bad_prefix_hash_and_chunk_boundary(self):
        self.prefix.write_bytes(b"#0 a\n#1 b\n#3 x\n#4 e\n")
        with self.assertRaises(ValueError):
            check.verify_prefix(self.roster, self.prefix, self.ids)
        self.prefix.write_bytes(b"#0 a\n#2 c\n#3 d\n#4 e\n")
        self.row["trace_prefix_sha256"] = check.sha(self.prefix)
        self.roster.write_text(json.dumps(self.row), encoding="utf-8")
        with self.assertRaises(ValueError):
            check.verify_prefix(self.roster, self.prefix, self.ids)

    def test_selected_trace_rejects_bad_sequences(self):
        for invalid in (
            self.valid.replace(b"+5 f\n", b""),
            self.valid.replace(b"+4 e\n", b"+4 e\n+4 e\n"),
            self.valid.replace(b"#4 e\n+4 e\n", b"+4 e\n#4 e\n"),
            self.valid.replace(b"#5 f\n+5 f\n", b"#0 a\n+0 a\n"),
            self.valid.replace(b"checked 4", b"checked 3"),
            self.valid.replace(b"#4 e\n", b"checked 4 selected groups of 6 in 1.0s\n#4 e\n"),
        ):
            with self.subTest(invalid=invalid):
                self.trace.write_bytes(invalid)
                with self.assertRaises(ValueError):
                    check.verify_selected_trace(self.trace, self.selected)
        self.trace.write_bytes(self.valid)
        with self.assertRaises(ValueError):
            check.verify_selected_trace(self.trace, self.selected, "0"*64)


if __name__ == "__main__":
    unittest.main()
