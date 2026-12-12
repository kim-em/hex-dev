"""Regression checks for source provenance and the offline input boundary."""

import contextlib
import io
import hashlib
import os
import subprocess
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import generate
import measure
import minimality
from provenance import dependencies, sources, imports
from verify_provenance import verify


class ConwayToolsTest(unittest.TestCase):
    def test_shared_cache_mismatch(self):
        with tempfile.TemporaryDirectory() as directory:
            here = Path(directory)
            data = json.loads((generate.HERE / "candidates.json").read_text())
            row = next(r for r in data["entries"] if (r["p"], r["n"]) == (2, 1))
            row["coeffs"] = [0, 1]
            (here / "candidates.json").write_text(json.dumps(data))
            with patch.object(generate, "HERE", here), patch.object(
                generate, "ROOT", generate.ROOT
            ):
                with patch.object(sys, "argv", ["generate.py", "--check"]):
                    with self.assertRaisesRegex(
                        ValueError, "Shared factorization corpus"
                    ):
                        generate.main()

    def test_duplicate_scope(self):
        with tempfile.TemporaryDirectory() as directory:
            scope = Path(directory) / "scope.json"
            scope.write_text("[[2, 1], [2, 1]]")
            with patch.object(generate, "ROOT", generate.ROOT):
                with patch.object(
                    sys, "argv", ["generate.py", "--check", "--scope", str(scope)]
                ):
                    with self.assertRaisesRegex(ValueError, "Duplicate scope"):
                        generate.main()

    def test_dependency_closure_records_primality(self):
        paths = dependencies(sources(["HexConway"]))
        self.assertIn(Path("HexBerlekamp/CertificateSyntax.lean"), paths)
        self.assertIn(Path("HexPrimality/Cert.lean"), paths)
        self.assertIn(Path("HexArith/Nat/Prime.lean"), paths)
        self.assertFalse(any(p.parts[0] == "HexConway" for p in paths))

    def test_import_qualifiers(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "Imports.lean"
            path.write_text(
                "\n".join(
                    [
                        "import A",
                        "public import B",
                        "private import C",
                        "meta import D",
                        "public meta import E",
                        "private meta import F",
                        "public import all G",
                        "meta import all H",
                        "public meta import all I",
                        "  import J -- trailing comment",
                    ]
                )
            )
            self.assertEqual(imports(path), list("ABCDEFGHIJ"))

    def test_provenance_and_mismatch(self):
        content = subprocess.check_output(["git", "show", "HEAD:lean-toolchain"])
        with tempfile.TemporaryDirectory() as directory:
            data = {
                "commit": "HEAD",
                "source_sha256": {
                    "lean-toolchain": hashlib.sha256(content).hexdigest()
                },
            }
            path = Path(directory) / "report.json"
            path.write_text(json.dumps(data))
            with contextlib.redirect_stdout(io.StringIO()):
                verify(path)
            binary = Path(directory) / "binary"
            binary.write_bytes(b"measured executable")
            data["binary_sha256"] = hashlib.sha256(binary.read_bytes()).hexdigest()
            path.write_text(json.dumps(data))
            with contextlib.redirect_stdout(io.StringIO()):
                verify(path, binary=binary)
            binary.write_bytes(b"different executable")
            with self.assertRaisesRegex(ValueError, "benchmark binary differs"):
                verify(path, binary=binary)
            data["source_sha256"]["lean-toolchain"] = "0" * 64
            path.write_text(json.dumps(data))
            with self.assertRaisesRegex(ValueError, "source differs"):
                verify(path)

    def test_minimality_rejects_later_choice(self):
        """A table entry that is admissible but not least cannot be certified."""
        table, _ = minimality.load()
        p, n = 5, 2
        R, r0, step, _, lower = minimality.entry_plan(p, n, table)
        primes = minimality.factor_n(p**n - 1)
        later = None
        for k in range(R + step, p**n, step):
            try:
                minimality.classify(p, n, k, lower, primes)
            except SystemExit:
                later = k
                break
        self.assertIsNotNone(later)
        mutated = dict(table)
        mutated[(p, n)] = minimality.of_rank(p, n, later)
        with self.assertRaisesRegex(SystemExit, "admissible"):
            minimality.certify(p, n, mutated)

    def test_minimality_stale_coefficient(self):
        """Moving an entry to an earlier candidate changes its committed proof."""
        table, _ = minimality.load()
        p, n = 5, 2
        R, r0, step, _, _ = minimality.entry_plan(p, n, table)
        mutated = dict(table)
        mutated[(p, n)] = minimality.of_rank(p, n, R - step)
        with tempfile.TemporaryDirectory() as a, tempfile.TemporaryDirectory() as b:
            minimality.generate(Path(a), [(p, 1), (p, n)], table)
            minimality.generate(Path(b), [(p, 1), (p, n)], mutated)
            rel = Path("HexGFqTheory/Minimality/Entries")
            old = "".join(q.read_text() for q in sorted((Path(a) / rel).glob("*.lean")))
            new = "".join(q.read_text() for q in sorted((Path(b) / rel).glob("*.lean")))
            self.assertNotEqual(old, new)

    def test_measure_child_usage(self):
        """`wait4` reports the child's CPU time, peak RSS and exit status."""
        child = [
            sys.executable,
            "-c",
            "import sys, time\n"
            "block = bytearray(64 << 20)\n"
            "end = time.process_time() + 0.2\n"
            "while time.process_time() < end: pass\n"
            "sys.exit(3)",
        ]
        with tempfile.TemporaryFile() as out:
            wall, status, usage = measure.run(child, out, None, lambda pid, t: False)
        self.assertEqual(os.waitstatus_to_exitcode(status), 3)
        self.assertGreaterEqual(usage.ru_utime + usage.ru_stime, 0.15)
        self.assertGreaterEqual(wall, 0.15)
        self.assertGreater(measure.max_rss_kib(usage), 64 << 10)
        text = measure.timing_text(child, wall, status, usage)
        self.assertRegex(text, r"Maximum resident set size \(kbytes\): \d+")
        self.assertIn("\tExit status: 3\n", text)

    def test_measure_stop_terminates(self):
        """A stop request terminates the process group and records the signal."""
        child = [sys.executable, "-c", "import time; time.sleep(60)"]
        with tempfile.TemporaryFile() as out:
            wall, status, usage = measure.run(child, out, None, lambda pid, t: t > 0.2)
        self.assertLess(wall, 30)
        self.assertEqual(os.waitstatus_to_exitcode(status), -15)
        text = measure.timing_text(child, wall, status, usage)
        self.assertIn("Command terminated by signal 15", text)


if __name__ == "__main__":
    unittest.main()
