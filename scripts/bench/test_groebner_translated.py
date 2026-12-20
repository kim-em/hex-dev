import json
import tarfile
from html import escape
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from scripts.bench import groebner_cactus as cactus
from scripts.bench import groebner_translated as translated
from scripts.bench import test_groebner_cactus as base
from scripts.bench.test_groebner_cactus import SUITE_SHA256

K, D, D_JL = 1.1, 0.012, 0.2
ANCHORS = {"msolve": dict(comparator="msolve-f4"), "msolve-f4": dict(comparator="msolve-f4"),
           "giac": dict(comparator="giac"), "groebnerjl": dict(comparator="groebnerjl")}


def write_run(root: Path) -> Path:
    """A collaborator's kit run: shared solvers at t_there = K t_here + D, Magma at twice and
    Maple at three times the static comparators' time here, plus identifying fields to scrub."""
    run = root / "run"
    run.mkdir()
    samples = []
    for f, family in enumerate(cactus.FAMILIES):
        for i in range(9):
            case, here = f"{family}{i}", 0.01 * (1 + i + f)
            for arm, mult, extra in [("msolve", 1, D), ("msolve-f4", 1, D), ("giac", 1, D),
                                     ("groebnerjl", 1, D_JL), ("magma", 2, D), ("maple-fgb", 3, D)]:
                for block in (0, 1):
                    status, error = "ok", None
                    if arm == "giac" and case == "eco8":
                        status = "skipped_reference_unsolved"
                    if arm == "magma" and case == "kat3":
                        status = "timeout"
                    if arm == "magma" and case == "kat5":
                        status = "output_limit"  # basis computed, write stopped by the file-size limit
                    if arm == "maple-fgb" and case == "kat5":
                        status, error = "solver_error", "Maple reported no basis: STATUS error file I/O error - file closed"
                    if arm == "maple-fgb" and case == "kat6":
                        status, error = "solver_error", "error reading /home/someone/script.mpl"
                    samples.append(dict(case=case, family=family, p=2, arm=arm, block=block, status=status,
                                        wall_nanos=round((K * mult * here + extra) * 1e9),
                                        basis_check="match" if status == "ok" else None, error=error,
                                        host="secret-host", command=["/home/someone/kit/bin"]))
    (run / "samples.jsonl").write_text("".join(json.dumps(s) + "\n" for s in samples))
    host = dict(host="secret-host", cpu=dict(model="Test CPU", logical_cpus=8, isa={}),
                memory=dict(memtotal_kib=16 * 2**20), os=dict(pretty_name="Test OS", kernel="k"))
    (run / "run.json").write_text(json.dumps(dict(
        kit="groebner-bench-kit", run_id="0123456789abcdef", corpus_suite_sha256=SUITE_SHA256, host=host,
        plan=dict(blocks=2, arms=["msolve", "magma"], protocol=dict(wall_seconds_per_process=300)),
        provenance=dict(magma=dict(version="2.29-4", binary="/usr/local/bin/magma"),
                        maple=dict(version="Maple 2026.2, X86 64 LINUX"), msolve=dict(commit="m")))))
    return run


class TranslatedTests(unittest.TestCase):
    def setUp(self):
        for target, value in [(cactus, ("SUITE_SHA256", SUITE_SHA256)), (translated, ("ANCHORS", ANCHORS))]:
            patch = mock.patch.object(target, *value)
            patch.start()
            self.addCleanup(patch.stop)

    def setup_records(self, root: Path) -> Path:
        records = base.CactusTests.fixture(self, root)
        translated.build(write_run(root), register=True, records_path=records)
        return records

    def test_fit_recovers_model(self):
        with tempfile.TemporaryDirectory() as directory:
            records = self.setup_records(Path(directory))
            entry = json.loads(records.read_text())["translated"]
            self.assertEqual(entry["model"], dict(k=K, d=D, d_own=dict(groebnerjl=D_JL)))
            data = cactus.load(records)
            t = data["translated"]
            self.assertLess(t["derivation"]["rms"], 1e-6)
            # kat3 timed out (Magma) and kat6 failed (Maple); kat5 was stopped by the output-file limit
            # after computing the basis, so it counts as solved at its elapsed time.
            self.assertEqual(t["derivation"]["solved"], dict(magma=89, **{"maple-fgb": 89}))
            self.assertEqual([(e["arm"], e["case"], e["blocks_stopped"]) for e in t["derivation"]["extrapolated"]],
                             [("magma", "kat5", 2), ("maple-fgb", "kat5", 2)])
            self.assertIn("kat5", t["systems"]["magma"]["seconds"])
            self.assertEqual(t["systems"]["maple-fgb"]["extrapolated"], ["kat5"])
            # Hex medians are b * scale * 1.005; Magma extrapolates to 2 b and Maple to 3 b.
            first = data["frames"][0]["translated"]
            self.assertAlmostEqual(first["magma"]["balanced"], 4.0 * 1.005 / 2, places=4)
            self.assertAlmostEqual(first["maple-fgb"]["balanced"], 4.0 * 1.005 / 3, places=4)
            self.assertAlmostEqual(t["derivation"]["validation"]["giac"]["error"], 1.0, places=6)

    def test_outputs_label_translation(self):
        with tempfile.TemporaryDirectory() as directory:
            records = self.setup_records(Path(directory))
            self.assertEqual(cactus.render(check=True, records=records), 0)
            data = cactus.load(records)
            latest = cactus.build_svg(data, data["frames"][-1:])
            history = cactus.build_svg(data, data["frames"])
            for text in (latest, history):
                self.assertIn(">Magma</text>", text)
                self.assertIn('stroke-dasharray="7 4"', text)
                self.assertIn(escape(translated.CAPTION), text)
                self.assertNotIn("translated", text.split("<metadata>")[0] + text.split("</metadata>")[1])
            ratio = data["frames"][-1]["translated"]["magma"]["balanced"]
            self.assertIn(f"Hex/Magma {ratio:.2f}×", latest)
            table = cactus.build_table(data)
            self.assertIn("## Magma and Maple\n\n" + translated.CAPTION, table)
            self.assertIn("| Magma | kat5 | 2/2 |", table)
            self.assertIn("Hex/Magma (est.)", table)
            self.assertIn("k = 1.1, d = 12 ms", table)

    def test_capsule_is_scrubbed(self):
        with tempfile.TemporaryDirectory() as directory:
            records = self.setup_records(Path(directory))
            entry = json.loads(records.read_text())["translated"]
            path = records.parent / entry["capsule"]
            raw = path.read_bytes()
            with tarfile.open(path) as tar:
                members = tar.getmembers()
                self.assertTrue(all(m.uid == 0 and m.gid == 0 and not m.uname and not m.gname and m.mtime == 0
                                    for m in members))
                self.assertTrue(all(m.type == tarfile.REGTYPE for m in members))  # no PAX headers
                body = b"".join(tar.extractfile(m).read() for m in members)
            self.assertNotIn(b"secret-host", body)
            self.assertNotIn(b"/home/", body)
            self.assertNotIn(b"/usr/", body)
            self.assertNotIn(b"kernel", body)
            self.assertIn(b"file I/O error", body)
            host = json.loads(next(b for b in body.split(b"\n}\n") if b"Test CPU" in b) + b"\n}")
            self.assertEqual(set(host), {"cpu", "logical_cpus", "memtotal_kib", "os"})
            self.assertTrue(raw)

    def test_model_must_match_record(self):
        with tempfile.TemporaryDirectory() as directory:
            records = self.setup_records(Path(directory))
            value = json.loads(records.read_text())
            value["translated"]["model"]["k"] = 1.0
            records.write_text(json.dumps(value))
            with self.assertRaisesRegex(ValueError, "differs from the record"):
                cactus.load(records)

    def test_without_translation_unchanged(self):
        with tempfile.TemporaryDirectory() as directory:
            records = base.CactusTests.fixture(self, Path(directory))
            data = cactus.load(records)
            self.assertIsNone(data["translated"])
            self.assertNotIn("translated", cactus.build_svg(data, data["frames"]))
            self.assertNotIn("Magma", cactus.build_table(data))


if __name__ == "__main__":
    unittest.main()
