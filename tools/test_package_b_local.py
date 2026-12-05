"""Regression tests for the frozen corpus and the local comparison protocol."""
from __future__ import annotations

import asyncio
import os
from pathlib import Path
import sys
import tempfile
import unittest

import bench_package_b_native as bench
from check_tree_budget_paired_parser import certificate, instance
from package_b_local import HOLDOUT_HASH, INSTANCE_HASH, WIRE_HASH, digest, materialize


class LocalAcceptanceTests(unittest.TestCase):
    def test_heldout_labels_and_historical_controls(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)
            cases = materialize(out, "holdout")
            self.assertEqual((len(cases), sum(c["expected"] for c in cases)), (12, 8))
            self.assertEqual([c["m"] for c in cases if "m" in c], [3, 6, 24, 96])
            self.assertNotIn(bench.WARM, {c["x"] for c in cases})
            for filename, expected in (("holdout-instances.tsv", HOLDOUT_HASH),
                                       ("instances.tsv", INSTANCE_HASH), ("verify.tsv", WIRE_HASH)):
                self.assertEqual(digest((out / filename).read_bytes()), expected)

    def test_fixed_bytes_and_semantic_controls(self):
        with tempfile.TemporaryDirectory() as d:
            out = Path(d)
            cases = materialize(out)
            self.assertEqual(len(cases), 9)
            self.assertEqual(digest((out / "instances.tsv").read_bytes()), INSTANCE_HASH)
            self.assertEqual(digest((out / "verify.tsv").read_bytes()), WIRE_HASH)
            lines = (out / "semantic-controls.tsv").read_text().splitlines()
            self.assertEqual(len(lines), 2)
            for line in lines:
                flag, x, y = line.split("\t")
                self.assertEqual(flag, "0")
                self.assertFalse(bench.valid_witness(x, y))

    def test_real_python_workers_on_negative_fraction(self):
        # Non-zero root, three traversals, and unreduced signed charges.
        x = instance(1, 1, [1, 1, 0], [1, 9, 3], [-6, 100, 1], [4, 1, 1], -6, 2)
        with tempfile.TemporaryDirectory() as d:
            for method in bench.METHODS[:3]:
                command = [sys.executable, bench.__file__, "--worker", method]
                r, y = asyncio.run(bench.trial(command, x, 4, Path(d) / "stderr", os.environ.copy()))
                self.assertEqual(r["status"], "feasible", r)
                self.assertTrue(bench.valid_witness(x, y))
                self.assertGreater(r["wall_ns"], 0)

    def test_timeout_and_malformed_response(self):
        # A transport fixture only. All production comparison runs require a native executable.
        warm = certificate([(1, [0, 1, 1, 1, 0]), (1, [0, 1, 0, 0, 1])])
        reply = f"feasible\ttest\t{warm}"
        prefix = "import sys,time\ninput()\nprint(sys.argv[1], flush=True)\ninput()\n"
        with tempfile.TemporaryDirectory() as d:
            for body, wall, status in [("time.sleep(5)", 0.2, "wall_limit"),
                                       ("print('not a reply', flush=True)", 4.0, "protocol_error")]:
                command = [sys.executable, "-c", prefix + body, reply]
                r, y = asyncio.run(bench.trial(command, bench.WARM, wall, Path(d) / "stderr",
                                               os.environ.copy()))
                self.assertEqual((r["phase"], r["status"], y), ("query", status, "-"))
        with self.assertRaises(ValueError):
            bench.parse_reply(b"solver_limit\tplain\t110\n")

    def test_only_complete_checked_pairs_have_a_ratio(self):
        case = {"name": "single"}
        records = []
        for method, times in [("hybrid", [1, 2, 100]), ("native-c", [2, 2, 400])]:
            records.extend(dict(case="single", method=method, rep=i, status="feasible",
                                expected_match=True, wall_ns=t) for i, t in enumerate(times))
        def native(ok=True):
            return bench.aggregate([case], records, 3, ok)["single"]["native-c"]
        self.assertEqual(native()["median_paired_time_over_hybrid"], 2)
        self.assertNotIn("median_paired_time_over_hybrid", native(False))
        records[-1]["status"] = "wall_limit"
        self.assertIsNone(native()["median_ms"])
        self.assertNotIn("median_paired_time_over_hybrid", native())


if __name__ == "__main__":
    unittest.main()
