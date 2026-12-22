"""Checks for the HexGroebner cactus-plot generator on synthetic capsules."""
import hashlib
import io
import json
import math
from pathlib import Path
import re
import tarfile
import tempfile
import unittest

from unittest import mock

from scripts.bench import groebner_cactus as cactus

SUITE = (json.dumps(dict(cases=[dict(name=f"{family}{i}", family=family, p=2, split="primary")
                                for family in cactus.FAMILIES for i in range(9)])) + "\n").encode()
SUITE_SHA256 = hashlib.sha256(SUITE).hexdigest()
# A later corpus: every input of SUITE plus three slower noon inputs.
ADDED = ["noon9", "noon10", "noon11"]
SUITE_V3 = (json.dumps(dict(protocol=dict(format=3, added=ADDED), cases=json.loads(SUITE)["cases"] + [
    dict(name=name, family="noon", p=2, split="primary") for name in ADDED])) + "\n").encode()
SUITE_V3_SHA256 = hashlib.sha256(SUITE_V3).hexdigest()


def campaign_files(campaign, *, hex_scale, fingerprint, comparator="msolve", signature=None,
                   hex_timeouts=(), comparator_timeouts=(), family_scale=None):
    """One completed campaign per family: Hex arm A, comparator arm B.

    A timeout entry is a case name (both blocks) or (case, block)."""
    files = {}
    for f, family in enumerate(cactus.FAMILIES):
        samples, ratios = [], []
        solved = {"A": 0, "B": 0}
        scale = hex_scale * (family_scale or {}).get(family, 1.0)
        for i in range(9):
            case = f"{family}{i}"
            done = {"A": 0, "B": 0}
            for block in (0, 1):
                b = 0.01 * (1 + i + f)
                a = b * scale * (1 + 0.01 * block)
                ok = {}
                for arm, seconds, timeouts in [("A", a, hex_timeouts), ("B", b, comparator_timeouts)]:
                    ok[arm] = case not in timeouts and (case, block) not in timeouts
                    done[arm] += ok[arm]
                    status = "ok" if ok[arm] else "timeout"
                    samples.append(dict(case=case, family=family, p=2, block=block, arm=arm,
                                        wall_nanos=int(round(seconds * 1e9)) if status == "ok" else 300 * 10**9,
                                        status=status, complete_basis_equal=arm == "B"))
                if ok["A"] and ok["B"]:
                    ratios.append(round(a * 1e9) / round(b * 1e9))
            for arm in "AB":
                solved[arm] += done[arm] == 2
        meta = dict(campaign_status="completed", source_unchanged=True, suite_sha256=SUITE_SHA256,
                    sampled=False, msolve_mode=2, binary_sha256_after=dict(A="c" * 64, B="d" * 64),
                    threads=1, timeout_seconds=300, corpus_split="primary", samples=samples,
                    source_fingerprint=fingerprint, manifest_binary_sha256=dict(compute="c" * 64),
                    binary_sha256=dict(A="c" * 64, B="d" * 64), comparator=comparator,
                    comparator_options=dict(msolve_signature_f4=signature))
        analysis = dict(per_family={family: cactus.geomean(ratios)} if ratios else {}, solved_cases=solved)
        files[f"{family}/{campaign}/metadata.json"] = meta
        files[f"{family}/{campaign}/analysis.json"] = analysis
        files[f"{family}/{campaign}/inputs/suite.json"] = SUITE
    return files


def frame_files(*, hex_scale, previous_scale, fingerprint, previous_sha="c" * 64, coverage=(),
                hex_timeouts=(), compute="e" * 64, v3=False, stalls=None):
    """A method-2 frame: frame.json and one three-arm campaign per input.

    Coverage inputs run arms A and B in two orders; the rest A, B and P in six.
    A timeout entry is a case name (every repetition) or (case, repetition).
    `v3` measures SUITE_V3, whose added inputs take msolve 2 s and Hex half that.
    `stalls` maps (case, arm, repetition) to a factor on that run's wall time only."""
    files = {"frame.json": dict(method=2, previous_commit="1" * 40, previous_compute_sha256=previous_sha,
                                orders=cactus.ORDERS, coverage_orders=cactus.COVERAGE_ORDERS,
                                coverage=sorted(coverage), jobs=14, **({"corpus": "v3"} if v3 else {}))}
    suite, digest = (SUITE_V3, SUITE_V3_SHA256) if v3 else (SUITE, SUITE_SHA256)
    for f, family in enumerate(cactus.FAMILIES):
        for i in range(9 + (3 if v3 and family == "noon" else 0)):
            case = f"{family}{i}"
            full = case not in coverage
            arms, orders = ("ABP", cactus.ORDERS) if full else ("AB", cactus.COVERAGE_ORDERS)
            b = 0.01 * (1 + i + f) if i < 9 else 2.0
            seconds = dict(A=b * (hex_scale if i < 9 else 0.5), B=b, P=b * previous_scale)
            samples, ratios, done = [], [], {arm: 0 for arm in arms}
            for block, order in enumerate(orders):
                ok = {}
                for arm in order:
                    ok[arm] = not (arm == "A" and (case in hex_timeouts or (case, block) in hex_timeouts))
                    done[arm] += ok[arm]
                    wall = int(round(seconds[arm] * (1 + 0.01 * block) * 1e9)) if ok[arm] else 300 * 10**9
                    stall = (stalls or {}).get((case, arm, block), 1)
                    samples.append(dict(case=case, family=family, p=2, block=block, arm=arm,
                                        wall_nanos=int(wall * stall),
                                        user_nanos=int(wall * 0.8), system_nanos=int(wall * 0.1),
                                        status="ok" if ok[arm] else "timeout",
                                        canonical_basis_sha256="h" + case if ok[arm] else None))
                if ok["A"]:
                    a, bb = [next(x["wall_nanos"] for x in samples if x["block"] == block and x["arm"] == arm)
                             for arm in "AB"]
                    ratios.append(a / bb)
            meta = dict(campaign_status="completed", source_unchanged=True, suite_sha256=digest,
                        sampled=False, msolve_mode=2, threads=1, timeout_seconds=300, corpus_split="primary",
                        samples=samples, source_fingerprint=fingerprint, manifest_binary_sha256=dict(compute=compute),
                        binary_sha256=dict(A=compute, B="d" * 64, **({"P": previous_sha} if full else {})),
                        comparator="msolve", comparator_options=dict(msolve_signature_f4=None),
                        selected_cases=[case], arms=arms, orders=orders, warmed={"A": []})
            meta["binary_sha256_after"] = dict(meta["binary_sha256"])
            unit = f"{family}/{case}/msolve"
            files[f"{unit}/metadata.json"] = meta
            files[f"{unit}/analysis.json"] = dict(
                per_family={family: cactus.geomean(ratios)} if ratios else {},
                solved_cases={arm: int(done[arm] == len(orders)) for arm in arms})
            files[f"{unit}/inputs/suite.json"] = suite
    return files


def write_capsule(path, top, files):
    with tarfile.open(path, "w:xz") as tar:
        for name, value in sorted(files.items()):
            data = value if isinstance(value, bytes) else json.dumps(value).encode()
            member = tarfile.TarInfo(f"{top}/{name}")
            member.size = len(data)
            tar.addfile(member, io.BytesIO(data))
    return hashlib.sha256(path.read_bytes()).hexdigest()


class CactusTests(unittest.TestCase):
    def setUp(self):
        for name, value in [("SUITE_SHA256", SUITE_SHA256), ("SUITE_V3_SHA256", SUITE_V3_SHA256),
                            ("CASES_V3", 93)]:
            patch = mock.patch.object(cactus, name, value)
            patch.start()
            self.addCleanup(patch.stop)

    def fixture(self, root: Path):
        raw = root / "raw"
        raw.mkdir()
        frames, statics = [], {}
        for order, (scale, fp, timeouts) in enumerate([(4.0, "aaaaaaaaaaaa", {"cyclic8", "kat8"}),
                                                        (2.0, "bbbbbbbbbbbb", {"cyclic8", ("noon3", 1)})]):
            name = f"frame{order}.tar.xz"
            digest = write_capsule(raw / name, f"frame{order}",
                                   campaign_files("msolve", hex_scale=scale, fingerprint=fp, hex_timeouts=timeouts,
                                                  family_scale={"eco": 4.0} if order else None))
            frames.append(dict(capsule=f"raw/{name}", capsule_sha256=digest, campaign="msolve",
                               commit=f"{order}" * 40, pr=100 + order, date="2026-01-0" + str(order + 1),
                               order=order, subject="perf: x", harness="h"))
        files = {}
        for key in cactus.STATIC:
            name, signature = cactus.IDENTITY[key]
            files.update(campaign_files(key, hex_scale=1.0, fingerprint="cccccccccccc", comparator=name,
                                        signature=signature,
                                        comparator_timeouts={"eco8"} if key == "singular" else ()))
        digest = write_capsule(raw / "static.tar.xz", "static", files)
        for key in cactus.STATIC:
            statics[key] = dict(capsule="raw/static.tar.xz", capsule_sha256=digest, campaign=key, harness="h")
        # deliberately out of order: rendering sorts frames by first-parent order
        records = root / "records.json"
        records.write_text(json.dumps(dict(format=1, frames=frames[::-1], comparators=statics)))
        return records

    def with_frame(self, root: Path, files: dict, name="frame2.tar.xz", order=2, **entry) -> Path:
        """The fixture plus a method-2 frame after frame 1, whose Hex is its previous arm."""
        records = self.fixture(root)
        digest = write_capsule(root / "raw" / name, "frame2", files)
        value = json.loads(records.read_text())
        value["frames"].append(dict(capsule=f"raw/{name}", capsule_sha256=digest, campaign="msolve",
                                    commit="2" * 40, pr=102, date="2026-01-03", order=order, subject="perf: y",
                                    harness="h", **entry))
        records.write_text(json.dumps(value))
        return records

    def test_method2_ratios(self):
        with tempfile.TemporaryDirectory() as directory:
            files = frame_files(hex_scale=1.5, previous_scale=2.0, fingerprint="eeeeeeeeeeee",
                                coverage={"cyclic8", "kat8"}, hex_timeouts={("noon3", 4)})
            data = cactus.load(self.with_frame(Path(directory), files))
            old, new = data["frames"][1], data["frames"][2]
            self.assertEqual((old["method"], new["method"]), (1, 2))
            self.assertEqual(new["previous"], "1" * 40)
            # headline: in-campaign Hex/msolve over every repetition of every jointly solved pair
            self.assertTrue(math.isclose(new["result"]["balanced"], 1.5, rel_tol=1e-6))
            noon = new["result"]["per_family"]["noon"]
            self.assertEqual((noon["pairs"], noon["solved"], noon["lost"]), (53, [8, 9], ["noon3"]))
            cyclic = new["result"]["per_family"]["cyclic"]
            self.assertEqual((cyclic["pairs"], cyclic["solved"]), (8 * 6 + 2, [9, 9]))
            # cross-checks: Hex/previous and chained from the previous frame. Method 1 did not
            # record CPU time, so the CPU chain stops there and the wall chain continues.
            self.assertEqual((old["clock"], new["clock"]), ("wall", "cpu"))
            self.assertTrue(math.isclose(new["step"]["balanced"], 0.75, rel_tol=1e-6))
            self.assertIsNone(new["chained"])
            for family in cactus.FAMILIES:
                expected = old["result"]["per_family"][family]["ratio"] * new["wall"]["step"]["per_family"][family]
                self.assertTrue(math.isclose(new["wall"]["chained"]["per_family"][family], expected, rel_tol=1e-12))
            self.assertTrue(math.isclose(new["wall"]["result"]["balanced"], 1.5, rel_tol=1e-6))
            self.assertIsNone(old["step"])
            self.assertEqual(len(new["hex"]), 89)
            self.assertEqual(new["unsolved"], ["noon3"])
            table = cactus.build_table(data)
            self.assertIn("- Method 1 (frames 1–2):", table)
            self.assertIn("- Method 2 (frame 3):", table)
            self.assertIn("Hex/previous | Chained | Wall Hex/msolve | Wall Hex/previous |", table)
            self.assertIn("| 3 | 3 | `222222222` | #102 | 2026-01-03 | `eeeeeeeeeeee` | 2 | v2 | 89/90 | cpu | 1.500 | — "
                          "| 1.500 | 0.750 | — | 1.500 | — | 1.500 | 0.750 |", table)
            history = cactus.build_svg(data, data["frames"])
            self.assertIn("Measurement method 1 (", history)
            self.assertIn(") from 222222222.", history)
            self.assertIn("method 2", cactus.build_svg(data, data["frames"][-1:]))

    def test_stalls_move_wall_not_cpu(self):
        """A run that stalls on the shared host inflates its wall time but not the CPU ratios."""
        with tempfile.TemporaryDirectory() as directory:
            stalls = {("eco3", "A", 1): 9.0, ("kat2", "B", 0): 9.0}
            files = frame_files(hex_scale=1.5, previous_scale=2.0, fingerprint="eeeeeeeeeeee", stalls=stalls)
            new = cactus.load(self.with_frame(Path(directory), files))["frames"][-1]
            self.assertTrue(math.isclose(new["result"]["balanced"], 1.5, rel_tol=1e-6))
            self.assertTrue(math.isclose(new["step"]["balanced"], 0.75, rel_tol=1e-6))
            self.assertTrue(math.isclose(new["step"]["per_family"]["eco"], 0.75, rel_tol=1e-6))
            wall = new["wall"]
            self.assertGreater(wall["step"]["per_family"]["eco"], 0.75 * 1.01)
            self.assertLess(wall["result"]["per_family"]["kat"]["ratio"], 1.5 * 0.99)
            self.assertTrue(math.isclose(wall["result"]["per_family"]["cyclic"]["ratio"], 1.5, rel_tol=1e-6))

    def test_corpus_change(self):
        """A v3 frame: its own headline, the msolve-slow headline, its v2 inputs, no chain across."""
        with tempfile.TemporaryDirectory() as directory:
            files = frame_files(hex_scale=1.5, previous_scale=2.0, fingerprint="eeeeeeeeeeee", v3=True)
            data = cactus.load(self.with_frame(Path(directory), files))
            old, new = data["frames"][1], data["frames"][2]
            self.assertEqual((old["corpus"], new["corpus"]), ("v2", "v3"))
            self.assertEqual((new["cases_total"], new["solved"]), (93, [93, 93]))
            # the figure and the v2-inputs ratio use the 90 v2 inputs only
            self.assertEqual(len(new["hex"]), 90)
            self.assertTrue(math.isclose(new["v2"]["balanced"], 1.5, rel_tol=1e-6))
            noon = new["result"]["per_family"]["noon"]["ratio"]
            self.assertTrue(math.isclose(noon, (1.5 ** 9 * 0.5 ** 3) ** (1 / 12), rel_tol=1e-6))
            self.assertTrue(math.isclose(new["result"]["balanced"], (1.5 ** 9 * noon) ** 0.1, rel_tol=1e-6))
            # second headline: only the added inputs take msolve at least 1 s
            self.assertEqual((new["slow"]["families"], new["slow"]["inputs"]["noon"]), (1, 3))
            self.assertTrue(math.isclose(new["slow"]["balanced"], 0.5, rel_tol=1e-6))
            self.assertIsNone(new["chained"])
            self.assertTrue(math.isclose(new["step"]["per_family"]["cyclic"], 0.75, rel_tol=1e-6))
            table = cactus.build_table(data)
            self.assertIn("- `f4-fixed-corpus-v2` (frames 1–2): 90 primary inputs.", table)
            self.assertIn("- `f4-fixed-corpus-v3` (frame 3): 93 primary inputs.", table)
            self.assertIn("| **corpus v3** |", table)
            self.assertIn("| 2 | v3 | 93/93 |", table)
            history = cactus.build_svg(data, data["frames"])
            self.assertIn("v2 inputs 1.50×, v3 ", history)
            self.assertIn("msolve ≥1 s 0.50×", history)
            # a frame whose campaigns carry another corpus than frame.json names is refused
            files["frame.json"].pop("corpus")
            other = Path(directory) / "other"
            other.mkdir()
            with self.assertRaisesRegex(ValueError, "pinned suite of its corpus"):
                cactus.load(self.with_frame(other, files))

    def test_frame_host(self):
        """`frame.json`'s `host` describes the measuring machine; frames without one say so."""
        with tempfile.TemporaryDirectory() as directory:
            files = frame_files(hex_scale=1.5, previous_scale=2.0, fingerprint="eeeeeeeeeeee")
            files["frame.json"]["host"] = "dedicated machine, leased cores"
            data = cactus.load(self.with_frame(Path(directory), files))
            self.assertEqual([f["host"] for f in data["frames"]], [None, None, "dedicated machine, leased cores"])
            table = cactus.build_table(data)
            self.assertIn(f"- Host (frames 1–2): {cactus.UNRECORDED_HOST}.", table)
            self.assertIn("- Host (frame 3): dedicated machine, leased cores.", table)

    def test_method2_previous_must_match(self):
        with tempfile.TemporaryDirectory() as directory:
            files = frame_files(hex_scale=1.5, previous_scale=2.0, fingerprint="eeeeeeeeeeee", previous_sha="9" * 64)
            with self.assertRaisesRegex(ValueError, "previous arm is not the Hex of an earlier frame"):
                cactus.load(self.with_frame(Path(directory), files))
            files = frame_files(hex_scale=1.5, previous_scale=2.0, fingerprint="eeeeeeeeeeee")
            files["kat/kat4/msolve/metadata.json"]["binary_sha256"]["P"] = "9" * 64
            files["kat/kat4/msolve/metadata.json"]["binary_sha256_after"]["P"] = "9" * 64
            other = Path(directory) / "other"
            other.mkdir()
            with self.assertRaisesRegex(ValueError, "did not time the previous frame's Hex"):
                cactus.load(self.with_frame(other, files))

    def test_method2_parent_previous(self):
        """A per-PR frame's previous arm is the commit before its PR, not a frame."""
        def parent(previous_sha="c" * 64):
            files = frame_files(hex_scale=1.5, previous_scale=2.0, fingerprint="eeeeeeeeeeee",
                                previous_sha=previous_sha)
            files["frame.json"]["previous_commit"] = "p" * 40
            return files

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for i, (files, entry, chained) in enumerate([
                    (parent(), dict(previous_order=5), True),  # the parent's Hex is frame 1's executable
                    (parent("9" * 64), dict(previous_order=5), False)]):  # Hex changed since frame 1
                (root / str(i)).mkdir()
                new = cactus.load(self.with_frame(root / str(i), files, order=10, **entry))["frames"][-1]
                self.assertEqual(new["previous"], "p" * 40)
                self.assertTrue(math.isclose(new["step"]["balanced"], 0.75, rel_tol=1e-6))
                self.assertEqual(new["wall"]["chained"] is not None, chained)
            for i, entry in enumerate([{}, dict(previous_order=1), dict(previous_order=10)]):
                (root / f"bad{i}").mkdir()
                with self.assertRaisesRegex(ValueError, "neither an earlier frame"):
                    cactus.load(self.with_frame(root / f"bad{i}", parent(), order=10, **entry))

    def test_method2_rebuilt_previous(self):
        """A rebuild of the previous frame's commit on a new host restarts the chain."""
        def rebuilt(previous_sha="9" * 64, mark=True):
            files = frame_files(hex_scale=1.5, previous_scale=2.0, fingerprint="eeeeeeeeeeee",
                                previous_sha=previous_sha)
            if mark:
                files["frame.json"]["previous_rebuilt"] = True
            return files

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "ok").mkdir()
            records = self.with_frame(root / "ok", rebuilt())
            new = cactus.load(records)["frames"][-1]
            self.assertEqual((new["previous"], new["previous_rebuilt"]), ("1" * 40, True))
            self.assertTrue(math.isclose(new["step"]["balanced"], 0.75, rel_tol=1e-6))
            self.assertIsNone(new["chained"])
            # the next frame chains from the rebuilt frame's own executable
            files = frame_files(hex_scale=1.5, previous_scale=1.5, fingerprint="eeeeeeeeeeee",
                                previous_sha="e" * 64)
            files["frame.json"]["previous_commit"] = "2" * 40
            digest = write_capsule(root / "ok" / "raw" / "frame3.tar.xz", "frame3", files)
            value = json.loads(records.read_text())
            value["frames"].append(dict(capsule="raw/frame3.tar.xz", capsule_sha256=digest, campaign="msolve",
                                        commit="3" * 40, pr=103, date="2026-01-04", order=3, subject="perf: z",
                                        harness="h"))
            records.write_text(json.dumps(value))
            self.assertIsNotNone(cactus.load(records)["frames"][-1]["chained"])
            (root / "unmarked").mkdir()
            with self.assertRaisesRegex(ValueError, "not the Hex of an earlier frame"):
                cactus.load(self.with_frame(root / "unmarked", rebuilt(mark=False)))
            (root / "same").mkdir()
            with self.assertRaisesRegex(ValueError, "marked rebuilt but is the recorded executable"):
                cactus.load(self.with_frame(root / "same", rebuilt("c" * 64)))

    def test_stage_sweep_hard_links(self):
        """Hard-linking omitted outputs into the staging copy packs a byte-identical capsule."""
        import os
        import shutil
        import subprocess
        import sys
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sweep = root / "sweep"
            unit = sweep / "kat" / "kat1" / "msolve"
            unit.mkdir(parents=True)
            big = b"basis line\n" * (cactus.packer.MAX_OUTPUT // 8)
            (unit / "kat1-b0-A.stdout").write_bytes(big)
            (unit / "kat1-b0-B.basis").write_bytes(big[::-1])
            (unit / "kat1-b0-A.stderr").write_text(f"ran in {cactus.ROOT}\n")  # small: rewritten in place
            (unit / "samples.jsonl").write_text(json.dumps(dict(case="kat1", repo=str(cactus.ROOT))) + "\n")
            before = {p: p.read_bytes() for p in sweep.rglob("*") if p.is_file()}
            packed = {}
            for name, stage in [("copied", shutil.copytree), ("linked", cactus.stage_sweep)]:
                staged = root / name / "f4-cactus-x"
                staged.parent.mkdir()
                stage(sweep, staged)
                linked = [(staged / p.relative_to(sweep)).stat().st_ino == p.stat().st_ino for p in sorted(before)]
                self.assertEqual(linked, [name == "linked" and p.suffix in (".stdout", ".basis")
                                          for p in sorted(before)])
                out = root / name / "capsule.tar.xz"
                subprocess.run([sys.executable, str(cactus.ROOT / "scripts/bench/groebner_comparator_capsule.py"),
                                str(staged), str(out)], check=True, capture_output=True)
                packed[name] = out.read_bytes()
            self.assertEqual(packed["copied"], packed["linked"])
            # the sweep keeps every file unchanged, the hard-linked outputs included
            self.assertEqual({p: p.read_bytes() for p in sweep.rglob("*") if p.is_file()}, before)
            self.assertTrue(all(os.stat(p).st_nlink == 1 for p in before))

    def test_omit_outputs(self):
        """Dropping each finished campaign's large outputs packs the same capsule as packing them."""
        import shutil
        import subprocess
        import sys
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sweep = root / "sweep"
            units = [sweep / "kat" / "kat1", sweep / "eco" / "eco2"]
            big = b"basis line\n" * (cactus.packer.MAX_OUTPUT // 8)
            for i, unit in enumerate(units):
                (unit / "msolve").mkdir(parents=True)
                (unit / "msolve" / f"{unit.name}-b0-A.stdout").write_bytes(big + bytes([i]))
                (unit / "msolve" / f"{unit.name}-b0-P.basis").write_bytes(big[::-1] + bytes([i]))
                (unit / "msolve" / f"{unit.name}-b0-B.stdout").write_bytes(b"small\n")  # under the limit: kept
                (unit / "msolve" / "samples.jsonl").write_text(json.dumps(dict(repo=str(cactus.ROOT))) + "\n")
            (sweep / "frame.json").write_text("{}\n")

            def pack(name, stage):
                staged = root / name / "f4-cactus-x"
                staged.parent.mkdir()
                stage(sweep, staged)
                out = root / name / "capsule.tar.xz"
                subprocess.run([sys.executable, str(cactus.ROOT / "scripts/bench/groebner_comparator_capsule.py"),
                                str(staged), str(out)], check=True, capture_output=True)
                return out.read_bytes()

            current = pack("current", shutil.copytree)  # the packer hashes every output itself
            for unit in units:
                cactus.omit_outputs(sweep, unit)
            left = sorted(p.name for p in sweep.rglob("*") if p.is_file())
            self.assertEqual(left, sorted([cactus.OMITTED] * 2 + ["eco2-b0-B.stdout", "kat1-b0-B.stdout",
                                                                  "samples.jsonl", "samples.jsonl", "frame.json"]))
            self.assertEqual(pack("dropped", cactus.stage_sweep), current)
            with tarfile.open(fileobj=io.BytesIO(current), mode="r:xz") as tar:
                omitted = tar.extractfile("f4-cactus-x/omitted-outputs.sha256").read().decode().splitlines()
                self.assertFalse(any(cactus.OMITTED in name for name in tar.getnames()))
            self.assertEqual(len(omitted), 4)

    def test_omit_outputs_per_run(self):
        """Dropping each run's large outputs right after it (`--omit-outputs`) packs the same capsule."""
        import shutil
        import subprocess
        import sys
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            sweep = root / "sweep"
            out = sweep / "kat" / "kat1" / "msolve"
            out.mkdir(parents=True)
            big = b"basis line\n" * (cactus.packer.MAX_OUTPUT // 8)
            prefixes = [f"kat1-b{block}-{arm}" for block in range(2) for arm in "ABP"]
            for i, prefix in enumerate(prefixes):
                (out / f"{prefix}.stdout").write_bytes(big + bytes([i]) if i % 3 != 1 else b"{}\n")
                (out / f"{prefix}.stderr").write_text(f"ran in {cactus.ROOT}\n")
                (out / f"{prefix}.rss").write_text("1234\n")
                if i % 3 == 1:
                    (out / f"{prefix}.basis").write_bytes(big[::-1] + bytes([i]))
            (out / "metadata.json").write_text(json.dumps(dict(repo=str(cactus.ROOT))) + "\n")
            (sweep / "frame.json").write_text("{}\n")

            def pack(name, tree, stage):
                staged = root / name / "f4-cactus-x"
                staged.parent.mkdir()
                stage(tree, staged)
                capsule = root / name / "capsule.tar.xz"
                subprocess.run([sys.executable, str(cactus.ROOT / "scripts/bench/groebner_comparator_capsule.py"),
                                str(staged), str(capsule)], check=True, capture_output=True)
                return capsule.read_bytes()

            current = pack("current", sweep, shutil.copytree)  # the packer hashes every output itself
            for prefix in prefixes:  # as the runner does after each run's checks
                cactus.packer.omit(out, out.glob(prefix + ".*"))
            cactus.omit_outputs(sweep, sweep / "kat" / "kat1")  # the end-of-campaign pass finds nothing left
            self.assertEqual(sorted(p.name for p in out.iterdir() if p.suffix in (".stdout", ".basis")),
                             [f"{p}.stdout" for p in prefixes[1::3]])
            self.assertEqual([p.name for p in out.glob(".*")], [cactus.OMITTED])
            self.assertEqual(len((out / cactus.OMITTED).read_text().splitlines()), 6)
            self.assertEqual(pack("per-run", sweep, cactus.stage_sweep), current)

    def test_kept_freezes(self):
        """Each frame's Hex freeze is kept for the next frame's previous arm; only the last two stay."""
        import os
        import time
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            store = root / "freezes"

            def freeze(commit, compute):
                path = root / "work" / commit / "freeze"
                (path / "binaries").mkdir(parents=True)
                (path / "binaries" / "compute").write_bytes(compute.encode())
                (path / "manifest.json").write_text(json.dumps(dict(commit=commit, binary_sha256=dict(compute=compute))))
                return path

            commits = [str(i) * 40 for i in range(1, 4)]
            for i, commit in enumerate(commits):
                kept = cactus.keep_freeze(freeze(commit, f"sha{i}"), commit, store)
                self.assertEqual(kept, store / commit[:9])
                os.utime(kept, (time.time() + i, time.time() + i))  # store order, independent of clock resolution
            self.assertEqual(sorted(d.name for d in store.iterdir()), [c[:9] for c in commits[1:]])
            self.assertEqual((store / commits[2][:9] / "binaries" / "compute").read_bytes(), b"sha2")
            # the previous frame's kept freeze is used only if it is that frame's recorded executable
            self.assertEqual(cactus.stored_freeze(dict(commit=commits[2], compute_sha256="sha2"), store),
                             store / commits[2][:9])
            self.assertIsNone(cactus.stored_freeze(dict(commit=commits[2], compute_sha256="other"), store))
            self.assertIsNone(cactus.stored_freeze(dict(commit=commits[0], compute_sha256="sha0"), store))
            # keeping the same commit again replaces its freeze
            again = root / "again"
            (again / "binaries").mkdir(parents=True)
            (again / "binaries" / "compute").write_bytes(b"sha2")
            (again / "manifest.json").write_text(json.dumps(dict(commit=commits[2], binary_sha256=dict(compute="sha2"))))
            cactus.keep_freeze(again, commits[2], store)
            self.assertEqual(sorted(d.name for d in store.iterdir()), [c[:9] for c in commits[1:]])

    def test_limits_revision(self):
        """A revision re-measures a frame's limit-stopped inputs under the new limits."""
        def revision(compute="e" * 64, coverage=("kat8",)):
            files = frame_files(hex_scale=1.5, previous_scale=2.0, fingerprint="ffffffffffff",
                                coverage={"kat8"}, compute=compute)
            keep = {"noon3", "kat8"}
            files = {k: v for k, v in files.items() if k == "frame.json" or k.split("/")[1] in keep}
            for k, v in files.items():
                if k.endswith("metadata.json"):
                    v.update(cpu_seconds=300, timeout_seconds=1200, output_bytes_per_file=2 * 2**30)
            files["frame.json"].update(limits=cactus.LIMITS, coverage=sorted(coverage),
                                       revision=dict(of="raw/frame2.tar.xz", cases=sorted(keep)))
            return files

        original = frame_files(hex_scale=1.5, previous_scale=2.0, fingerprint="eeeeeeeeeeee",
                               coverage={"kat8"}, hex_timeouts={"noon3", "kat8"})
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            for i, (files, error) in enumerate([(revision(), None),
                                                (revision(compute="9" * 64), "executables"),
                                                (revision(coverage=()), "schedule")]):
                (root / str(i)).mkdir()
                records = self.with_frame(root / str(i), original)
                digest = write_capsule(root / str(i) / "raw" / "rev.tar.xz", "rev", files)
                value = json.loads(records.read_text())
                value["frames"][-1]["revision"] = dict(capsule="raw/rev.tar.xz", capsule_sha256=digest,
                                                       cases=["kat8", "noon3"])
                records.write_text(json.dumps(value))
                if error:
                    with self.assertRaisesRegex(ValueError, error):
                        cactus.load(records)
                    continue
                (root / "plain").mkdir()
                before = cactus.load(self.with_frame(root / "plain", original))
                new = cactus.load(records)["frames"][-1]
                self.assertEqual(new["revised"], ["kat8", "noon3"])
                self.assertEqual(len(new["hex"]), 90)
                self.assertEqual(len(before["frames"][-1]["hex"]), 88)
                self.assertIn("2r", cactus.build_table(cactus.load(records)))

    def test_method2_rejects_bad_campaigns(self):
        def mutate_bases(files):
            files["eco/eco2/msolve/metadata.json"]["samples"][4]["canonical_basis_sha256"] = "other"

        def mutate_slot(files):
            files["eco/eco2/msolve/metadata.json"]["samples"].pop()

        def mutate_schedule(files):
            files["eco/eco2/msolve/metadata.json"]["orders"] = cactus.COVERAGE_ORDERS

        def mutate_cold(files):
            files["eco/eco2/msolve/metadata.json"]["warmed"] = None

        def mutate_missing(files):
            del files["eco/eco2/msolve/metadata.json"]

        for mutate, message in [(mutate_bases, "bases of A and"), (mutate_slot, "schedule slot"),
                                (mutate_schedule, "method-2 schedule"), (mutate_cold, "method-2 schedule"),
                                (mutate_missing, "missing campaign")]:
            with self.subTest(mutate.__name__), tempfile.TemporaryDirectory() as directory:
                files = frame_files(hex_scale=1.5, previous_scale=2.0, fingerprint="eeeeeeeeeeee")
                mutate(files)
                with self.assertRaisesRegex(ValueError, message):
                    cactus.load(self.with_frame(Path(directory), files))

    def test_unit_cost(self):
        self.assertEqual(cactus.unit_cost([2.0, 1.0], True), 30.0)
        self.assertEqual(cactus.unit_cost([None, 1.0], False), 2 * (cactus.TIMEOUT + 1.0))

    def test_ratios_and_coverage(self):
        with tempfile.TemporaryDirectory() as directory:
            data = cactus.load(self.fixture(Path(directory)))
            first, last = data["frames"]
            self.assertEqual([f["pr"] for f in data["frames"]], [100, 101])
            # noon3 finished one block only: unsolved, but its completed pair still scores
            self.assertEqual((len(first["hex"]), len(last["hex"])), (88, 88))
            self.assertEqual(len(last["msolve"]), 90)
            noon = last["result"]["per_family"]["noon"]
            self.assertEqual((noon["pairs"], noon["solved"], noon["lost"]), (17, [8, 9], ["noon3"]))
            eco = last["result"]["per_family"]["eco"]["ratio"]
            self.assertTrue(math.isclose(eco, 8.0 * math.sqrt(1.01), rel_tol=1e-6))
            # equal family weights: eco's 4x counts once, not by its pair count
            expected = cactus.geomean([last["result"]["per_family"][f]["ratio"] for f in cactus.FAMILIES])
            self.assertTrue(math.isclose(last["result"]["balanced"], expected, rel_tol=1e-12))
            self.assertTrue(math.isclose(expected, 2.0 * math.sqrt(1.01) * 4 ** 0.1, rel_tol=1e-3))
            self.assertEqual(last["result"]["per_family"]["cyclic"]["solved"], [8, 9])
            self.assertEqual(len(data["statics"]["singular"]["times"]), 89)
            self.assertEqual(last["hex"], sorted(last["hex"]))

    def test_outputs(self):
        with tempfile.TemporaryDirectory() as directory:
            data = cactus.load(self.fixture(Path(directory)))
            history = cactus.build_svg(data, data["frames"])
            latest = cactus.build_svg(data, data["frames"][-1:])
            self.assertEqual(history, cactus.build_svg(data, data["frames"]))
            self.assertIn('attributeName="d"', history)
            self.assertNotIn("<animate", latest)
            # every tweened path keeps one vertex per corpus input
            values = re.search(r'attributeName="d" values="([^"]*)"', history).group(1).split(";")
            self.assertTrue(all(v.count("L") == cactus.CASES - 1 for v in values))
            for text in (history, latest):
                self.assertIn("#101", text)
                self.assertIn("bbbbbbbbbbbb", text)
                self.assertIn("frame1.tar.xz", text)
                self.assertIn("static.tar.xz", text)
            self.assertIn("aaaaaaaaaaaa", history)
            # the latest-frame figure names only the records it draws
            self.assertNotIn("aaaaaaaaaaaa", latest)
            self.assertNotIn("frame0.tar.xz", latest)
            table = cactus.build_table(data)
            self.assertIn("| cyclic |", table)
            self.assertIn("8/9", table)
            self.assertIn("loses coverage: noon3", table)
            self.assertIn("| triangular | 2.010 | 18 | 9/9 | slower |", table)

    def test_capsule_digest_checked(self):
        with tempfile.TemporaryDirectory() as directory:
            records = self.fixture(Path(directory))
            value = json.loads(records.read_text())
            value["frames"][0]["capsule_sha256"] = "0" * 64
            records.write_text(json.dumps(value))
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                cactus.load(records)

    def test_analysis_cross_check(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            records = self.fixture(root)
            files = campaign_files("msolve", hex_scale=3.0, fingerprint="dddddddddddd")
            files["kat/msolve/analysis.json"] = dict(per_family=dict(kat=9.0))
            digest = write_capsule(root / "raw/bad.tar.xz", "bad", files)
            value = json.loads(records.read_text())
            value["frames"].append(dict(value["frames"][0], capsule="raw/bad.tar.xz", capsule_sha256=digest, order=5))
            records.write_text(json.dumps(value))
            with self.assertRaisesRegex(ValueError, "differs from analysis"):
                cactus.load(records)

    def test_frame_requires_default_msolve(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            records = self.fixture(root)
            files = campaign_files("msolve", hex_scale=3.0, fingerprint="dddddddddddd", signature=0)
            digest = write_capsule(root / "raw/plain.tar.xz", "plain", files)
            value = json.loads(records.read_text())
            value["frames"].append(dict(value["frames"][0], capsule="raw/plain.tar.xz", capsule_sha256=digest, order=5))
            records.write_text(json.dumps(value))
            with self.assertRaisesRegex(ValueError, "not msolve"):
                cactus.load(records)

    def test_missing_family_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            records = self.fixture(root)
            files = campaign_files("msolve", hex_scale=3.0, fingerprint="dddddddddddd")
            del files["eco/msolve/metadata.json"]
            digest = write_capsule(root / "raw/partial.tar.xz", "partial", files)
            value = json.loads(records.read_text())
            value["frames"].append(dict(value["frames"][0], capsule="raw/partial.tar.xz", capsule_sha256=digest, order=5))
            records.write_text(json.dumps(value))
            with self.assertRaisesRegex(ValueError, "missing campaign"):
                cactus.load(records)


    def test_output_limit_counts_as_completed(self):
        """A run stopped by the output-file limit completes at its elapsed time; a mix with a timeout does not solve."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            records = self.fixture(root)
            files = campaign_files("msolve", hex_scale=3.0, fingerprint="dddddddddddd",
                                   comparator_timeouts={"kat8", "noon8"}, hex_timeouts={"kat8", "noon8"})
            for family, case, stops in [("kat", "kat8", {0: "output_limit", 1: "output_limit"}),
                                        ("noon", "noon8", {0: "output_limit"})]:
                for sample in files[f"{family}/msolve/metadata.json"]["samples"]:
                    if sample["case"] == case and sample["arm"] == "B" and sample["block"] in stops:
                        sample.update(status=stops[sample["block"]], returncode=153, wall_nanos=5 * 10**9)
            # an older capture records the same stop as `failed` with 128 + SIGXFSZ
            files["kat/msolve/metadata.json"]["samples"][-1]["status"] = "failed"
            digest = write_capsule(root / "raw/capped.tar.xz", "capped", files)
            value = json.loads(records.read_text())
            value["frames"].append(dict(value["frames"][0], capsule="raw/capped.tar.xz", capsule_sha256=digest,
                                        order=5, commit="5" * 40))
            records.write_text(json.dumps(value))
            data = cactus.load(records)
            latest = data["frames"][-1]
            self.assertEqual(len(latest["msolve"]), 89)  # kat8 solved; noon8 has a timed-out block
            self.assertEqual([c[:4] for c in latest["capped"]], [("B", "kat8", 2, 2), ("B", "noon8", 1, 2)])
            self.assertEqual(latest["result"]["per_family"]["kat"]["lost"], ["kat8"])
            table = cactus.build_table(data)
            self.assertIn("| frame 3 `555555555` | msolve | kat8 | 2/2 | 5.0, 5.0 | yes |", table)
            self.assertIn("| frame 3 `555555555` | msolve | noon8 | 1/2 | 5.0 | no |", table)
            self.assertIn("output-file limit", cactus.build_svg(data, data["frames"][-1:]))

    def test_output_limit_cpu_view(self):
        """Under method 2 an output-limited run also completes at its CPU time in the CPU view."""
        with tempfile.TemporaryDirectory() as directory:
            files = frame_files(hex_scale=1.5, previous_scale=2.0, fingerprint="eeeeeeeeeeee")
            unit = "kat/kat3/msolve"
            for sample in files[f"{unit}/metadata.json"]["samples"]:
                if sample["arm"] == "B":
                    sample.update(status="output_limit", returncode=153)
            files[f"{unit}/analysis.json"] = dict(per_family={}, solved_cases=dict(A=1, B=0, P=1))
            new = cactus.load(self.with_frame(Path(directory), files))["frames"][-1]
            for view in (new, new["wall"]):
                kat = view["result"]["per_family"]["kat"]
                self.assertEqual((kat["solved"], kat["lost"], kat["pairs"]), ([9, 9], [], 54))
            self.assertTrue(math.isclose(new["result"]["balanced"], 1.5, rel_tol=1e-6))

    def test_render_check(self):
        with tempfile.TemporaryDirectory() as directory:
            records = self.fixture(Path(directory))
            self.assertEqual(cactus.render(records=records), 0)
            self.assertEqual(cactus.render(check=True, records=records), 0)
            (records.parent / cactus.OUTPUTS["table"]).write_text("stale\n")
            self.assertEqual(cactus.render(check=True, records=records), 1)

    def test_excluded_frame(self):
        with tempfile.TemporaryDirectory() as directory:
            records = self.fixture(Path(directory))
            value = json.loads(records.read_text())
            first = next(f for f in value["frames"] if f["order"] == 0)
            first["excluded"] = "measurement artifact"
            records.write_text(json.dumps(value))
            texts = {path.name: text for path, text in cactus.outputs(records).items()}
            history = texts[cactus.OUTPUTS["history"]]
            self.assertNotIn("aaaaaaaaaaaa", history)
            self.assertNotIn("<animate", history)
            self.assertIn("frame 1/1", history)
            table = texts[cactus.OUTPUTS["table"]]
            self.assertIn("| 1 | excluded | `000000000` |", table)
            self.assertIn("| 2 | 1 | `111111111` |", table)
            self.assertIn("Excluded from the animation: measurement artifact", table)
            self.assertIn("frame0.tar.xz", table)  # its records stay listed
            for latest, reason in [(True, "x"), (False, " ")]:
                value = json.loads(records.read_text())
                for f in value["frames"]:
                    f.pop("excluded", None)
                    if (f["order"] == 1) == latest:
                        f["excluded"] = reason
                records.write_text(json.dumps(value))
                with self.assertRaisesRegex(ValueError, "latest frame|needs a reason"):
                    cactus.load(records)

    def test_timeline(self):
        keys, total = cactus.held_keys(3)
        self.assertEqual(len(keys), 6)
        self.assertEqual((keys[0], keys[-1]), (0.0, 1.0))
        self.assertEqual(keys, sorted(keys))
        for i in range(3):
            vals, times = cactus.timeline(i, 3)
            times = [float(t) for t in times.split(";")]
            self.assertEqual(times[0], 0.0)
            self.assertEqual(times, sorted(times))
            self.assertEqual(len(vals.split(";")), len(times))
        # labels change mid-tween, between one frame's hold and the next
        switches, _ = cactus.label_switch(3)
        self.assertTrue(keys[1] < switches[1] < keys[2])

    def test_mislabelled_comparator(self):
        with tempfile.TemporaryDirectory() as directory:
            records = self.fixture(Path(directory))
            value = json.loads(records.read_text())
            value["comparators"]["giac"]["campaign"] = "singular"
            records.write_text(json.dumps(value))
            with self.assertRaisesRegex(ValueError, "not giac"):
                cactus.load(records)

    def test_missing_slot_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            records = self.fixture(root)
            files = campaign_files("msolve", hex_scale=3.0, fingerprint="dddddddddddd", hex_timeouts={"kat2"})
            meta = files["kat/msolve/metadata.json"]
            meta["samples"] = [s for s in meta["samples"] if not (s["case"] == "kat2" and s["arm"] == "A"
                                                                   and s["block"] == 1)]
            digest = write_capsule(root / "raw/gap.tar.xz", "gap", files)
            value = json.loads(records.read_text())
            value["frames"].append(dict(value["frames"][0], capsule="raw/gap.tar.xz", capsule_sha256=digest, order=5))
            records.write_text(json.dumps(value))
            with self.assertRaisesRegex(ValueError, "schedule slot"):
                cactus.load(records)

    def test_unknown_case_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            records = self.fixture(root)
            files = campaign_files("msolve", hex_scale=3.0, fingerprint="dddddddddddd")
            for sample in files["kat/msolve/metadata.json"]["samples"]:
                if sample["case"] == "kat2":
                    sample["case"] = "kat99"
            digest = write_capsule(root / "raw/odd.tar.xz", "odd", files)
            value = json.loads(records.read_text())
            value["frames"].append(dict(value["frames"][0], capsule="raw/odd.tar.xz", capsule_sha256=digest, order=5))
            records.write_text(json.dumps(value))
            with self.assertRaisesRegex(ValueError, "not a kat input"):
                cactus.load(records)

    def test_rebuilt_executable_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            records = self.fixture(root)
            files = campaign_files("msolve", hex_scale=3.0, fingerprint="dddddddddddd")
            files["eco/msolve/metadata.json"]["binary_sha256_after"]["B"] = "e" * 64
            digest = write_capsule(root / "raw/moved.tar.xz", "moved", files)
            value = json.loads(records.read_text())
            value["frames"].append(dict(value["frames"][0], capsule="raw/moved.tar.xz", capsule_sha256=digest, order=5))
            records.write_text(json.dumps(value))
            with self.assertRaisesRegex(ValueError, "frozen deterministic executables"):
                cactus.load(records)

    def test_comparator_env(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "comparators.env"
            path.write_text("HEX_CMP_TIME='/opt/x y/env/bin/time'\nHEX_CMP_CCWRAP='/opt/x y/ccwrap'\n")
            env = cactus.comparator_env(path)
            self.assertEqual(env["HEX_CMP_CCWRAP"], "/opt/x y/ccwrap")
            self.assertEqual(env["HEX_CMP_TIME"], "/opt/x y/env/bin/time")
            self.assertEqual(env["HEX_CMP_ENV"], str(path.resolve()))

    def test_capsule_leaks(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "c.tar.xz"
            write_capsule(path, "c", {"a/metadata.json": {"host": "build-box-7"}, "b.json": {"home": str(Path.home())}})
            found = cactus.capsule_leaks(path, ["build-box-7"])
            self.assertIn("build-box-7", found)
            self.assertIn(str(Path.home()), found)

    def test_identifying_strings(self):
        node = mock.Mock(nodename="build-box-7")
        note = "the largest measurement runner, on build-box-7"
        with mock.patch.object(cactus.getpass, "getuser", return_value="runner"), \
                mock.patch.object(cactus.os, "uname", return_value=node), \
                mock.patch.object(cactus.Path, "home", return_value=Path("/home/runner")):
            with mock.patch.dict(cactus.os.environ, {"GITHUB_ACTIONS": "true"}):
                self.assertEqual(cactus.leaks(note), [])
                self.assertEqual(cactus.leaks("built in /home/runner/work"), ["/home/runner"])
            with mock.patch.dict(cactus.os.environ, {"GITHUB_ACTIONS": ""}):
                self.assertEqual(cactus.leaks(note), ["build-box-7", "runner"])

    def test_pr_number(self):
        self.assertEqual(cactus.pr_number("perf(groebner): x (#11045)"), 11045)
        self.assertEqual(cactus.pr_number("Merge pull request #11062 from kim-em/x"), 11062)
        self.assertIsNone(cactus.pr_number("doc: no number"))


if __name__ == "__main__":
    unittest.main()
