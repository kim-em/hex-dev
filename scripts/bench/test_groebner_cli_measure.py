"""Memory observations remain optional when a measured process is killed."""
from pathlib import Path
import tempfile
import errno
import json
from unittest import mock
import unittest

from scripts.bench.groebner_cli_measure import (read_rss, atomic_json, checkpoint_sample, check_orders,
                                                shared_libraries, warm)


class RssTests(unittest.TestCase):
    def test_missing_or_interrupted_output(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'rss'
            self.assertIsNone(read_rss(path))
            for text in ['', '\n', 'Command terminated by signal 9\n', 'partial']:
                path.write_text(text)
                self.assertIsNone(read_rss(path))

    def test_completed_failure_memory(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'rss'
            path.write_text('Command exited with non-zero status 1\n12345\n')
            self.assertEqual(read_rss(path), 12345)

    def test_zero_and_malformed_values(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'rss'
            path.write_text('0\n')
            self.assertEqual(read_rss(path), 0)
            for text in ['-1', '1.5', '123 KiB', '١٢٣']:
                path.write_text(text)
                self.assertIsNone(read_rss(path))


class CheckpointTests(unittest.TestCase):
    def test_partial_write_preserves_previous_metadata(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'metadata.json'
            atomic_json(path, {'samples': [{'wall_nanos': 123456789}]})
            previous = path.read_bytes()
            def fail(value, stream, **kwargs):
                stream.write('{"partial":')
                raise OSError(errno.ENOSPC, 'disk full')
            with mock.patch('scripts.bench.groebner_cli_measure.json.dump', side_effect=fail):
                with self.assertRaises(OSError):
                    atomic_json(path, {'samples': []})
            self.assertEqual(path.read_bytes(), previous)
            self.assertFalse(path.with_name('metadata.json.pending').exists())

    def test_failed_replace_preserves_previous_metadata(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / 'metadata.json'
            atomic_json(path, {'campaign_status': 'running'})
            with mock.patch('scripts.bench.groebner_cli_measure.os.replace',
                            side_effect=OSError(errno.ENOSPC, 'disk full')):
                with self.assertRaises(OSError):
                    atomic_json(path, {'campaign_status': 'completed'})
            self.assertEqual(json.loads(path.read_text()), {'campaign_status': 'running'})

    def test_exact_sample_journal_survives_metadata_failure(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            metadata = {'samples': []}
            atomic_json(root / 'metadata.json', metadata)
            record = {'schedule_index': 0, 'wall_nanos': 1234567890123,
                      'command': ['producer', '--scheduling', 'degree'], 'status': 'ok'}
            with mock.patch('scripts.bench.groebner_cli_measure.atomic_json',
                            side_effect=OSError(errno.ENOSPC, 'disk full')):
                with self.assertRaises(OSError):
                    checkpoint_sample(root, metadata, record)
            self.assertEqual(json.loads((root / 'samples.jsonl').read_text()), record)
            self.assertEqual(json.loads((root / 'metadata.json').read_text()), {'samples': []})

    def test_checkpoint_preserves_precise_samples_in_order(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            metadata = {'samples': []}
            rows = [{'schedule_index': i, 'wall_nanos': 9876543210+i} for i in range(3)]
            for row in rows:
                checkpoint_sample(root, metadata, row)
            self.assertEqual([json.loads(line) for line in
                              (root / 'samples.jsonl').read_text().splitlines()], rows)
            self.assertEqual(json.loads((root / 'metadata.json').read_text()), metadata)


class ScheduleTests(unittest.TestCase):
    def test_balanced_orders(self):
        check_orders(['AB', 'BA'], 'AB')
        check_orders(['ABP', 'BPA', 'PAB', 'PBA', 'APB', 'BAP'], 'ABP')
        check_orders(['ABP', 'BPA', 'PAB'], 'ABP')  # a Latin square also balances positions
        check_orders(['ARMB', 'RBAM', 'BMRA', 'MABR'], 'ABRM')  # Williams square
        check_orders(['ARMB', 'BMRA'], 'ABRM')  # an order and its reverse: equal mean positions

    def test_unbalanced_or_foreign_orders(self):
        for orders, arms in [(['AB'], 'AB'), (['AB', 'AB'], 'AB'), (['ABP', 'BAP'], 'ABP'),
                             (['AB', 'BA'], 'ABP'), (['ABP', 'BPA', 'PAB'], 'AB'), ([], 'AB'),
                             (['ARMB', 'RBAM'], 'ABRM')]:
            with self.assertRaises(ValueError):
                check_orders(orders, arms)


class WarmTests(unittest.TestCase):
    def test_ldd_parsing(self):
        output = ('\tlinux-vdso.so.1 (0x00007ffd)\n'
                  '\tlibneogb.so.4 => /opt/m/src/neogb/.libs/libneogb.so.4 (0x00007f)\n'
                  '\tlibflint.so.19 => not found\n'
                  '\t/lib64/ld-linux-x86-64.so.2 (0x00007f)\n')
        self.assertEqual(shared_libraries(output),
                         ['/opt/m/src/neogb/.libs/libneogb.so.4', '/lib64/ld-linux-x86-64.so.2'])

    def test_warm_reads_the_executable(self):
        with tempfile.TemporaryDirectory() as directory:
            script = Path(directory) / 'tool'
            script.write_text('#!/bin/sh\n')
            read = warm(script, {})
            self.assertEqual(read[0]['path'], str(script.resolve()))
            self.assertEqual(read[0]['bytes'], 10)


if __name__ == '__main__':
    unittest.main()


class BasisDigestTests(unittest.TestCase):
    """Bases are kept only as digests, computed without a second full copy."""

    @staticmethod
    def basis(seed, polys, terms):
        import random
        rng = random.Random(seed)
        return [[[[rng.randrange(5) for _ in range(6)], rng.randrange(1, 31)] for _ in range(terms)]
                for _ in range(polys)]

    def test_same_digest_as_the_whole_encoding(self):
        import hashlib
        from scripts.oracle.groebner_singular import canonical
        from scripts.bench.groebner_cli_measure import basis_digest, canonical_in_place
        for basis in [[], [[]], [[[[0, 1], 3]], []], self.basis(1, 40, 7), self.basis(2, 3, 1) * 2]:
            expected = canonical(json.loads(json.dumps(basis)))
            digest = hashlib.sha256(json.dumps(expected, separators=(",", ":")).encode()).hexdigest()
            got = canonical_in_place(json.loads(json.dumps(basis)))
            self.assertEqual(got, expected)
            self.assertEqual(basis_digest(got), digest)

    def test_runner_holds_about_one_output(self):
        """Canonicalising and hashing a parsed output allocates little beyond the output itself."""
        import tracemalloc
        from scripts.bench.groebner_cli_measure import basis_digest, canonical_in_place
        text = json.dumps(dict(kind="unchecked_candidate", basis=self.basis(3, 2000, 20)))
        tracemalloc.start()
        try:
            payload = json.loads(text)
            parsed = tracemalloc.get_traced_memory()[0]
            tracemalloc.reset_peak()
            basis = canonical_in_place(payload.pop("basis"))
            basis_digest(basis)
            extra = tracemalloc.get_traced_memory()[1] - parsed
        finally:
            tracemalloc.stop()
        # The previous path (canonical copy plus one encoded string) added about one parsed output.
        self.assertLess(extra, parsed // 10)


class StreamedDigestTests(unittest.TestCase):
    """Streamed readers give the whole-parse digest without holding the output whole."""

    @staticmethod
    def basis(seed, polys, terms, n=6, p=2147483647):
        import random
        rng = random.Random(seed)
        return [[[[rng.randrange(4) for _ in range(n)], rng.randrange(p)] for _ in range(rng.randrange(terms + 1))]
                for _ in range(polys)]

    @staticmethod
    def whole(basis):
        from scripts.bench.groebner_cli_measure import basis_digest, canonical_in_place
        return basis_digest(canonical_in_place(json.loads(json.dumps(basis))))

    def compact(self, basis, n):
        from scripts.bench.groebner_comparators import CompactBasis
        compact = CompactBasis(n)
        for f in basis:
            compact.add(f)
        return compact

    def test_compact_digest(self):
        cases = [([], 6), ([[]], 6), ([[[[], 5]], [[[], 2]]], 0), ([[[[1], 3], [[1], 2], [[0], 9]]], 1),
                 ([[[[0, 1], 2 ** 64 - 1]], [[[2 ** 32 - 1, 0], 0]]], 2),
                 (self.basis(1, 60, 9), 6), (self.basis(2, 5, 3) * 3, 6), (self.basis(3, 40, 4, n=3, p=3), 3)]
        for basis, n in cases:
            compact = self.compact(basis, n)
            self.assertEqual(compact.digest(), self.whole(basis))
            self.assertEqual(len(compact), sum(1 for f in basis if f))

    def test_compact_rejects_what_it_cannot_hold(self):
        from scripts.bench.groebner_comparators import CompactBasis, Unrepresentable
        for terms in ([[[0, 0], -1]], [[[0, 0], 2 ** 64]], [[[0, -1], 1]], [[[0, 2 ** 32], 1]], [[[0], 1]],
                      [[[0, 0], 1.0]], [[[0, True], 1]], [[[0, 0], True]]):
            with self.assertRaises(Unrepresentable):
                CompactBasis(2).add(terms)

    @staticmethod
    def candidate(basis, n=6, layout="current", gap=""):
        head = json.dumps({"kind": "unchecked_candidate", "p": 31, "variables": n, "order": "grevlex",
                           "statistics": {"pairs": 3, "basis": 2}}, separators=(",", ":"))
        polys = ("," + gap).join(json.dumps(f, separators=(",", ":")) for f in basis)
        if layout == "current":
            return head[:-1] + ',"basis":[' + gap + polys + gap + '],"candidateNanos":12}\n'
        return head[:-1] + ',"candidateNanos":12,"basis":[' + polys + ']}\n'

    def test_candidate_matches_the_whole_parse(self):
        from scripts.bench.groebner_cli_measure import read_candidate, basis_digest
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "out.stdout"
            for basis, layout, gap in [(self.basis(4, 50, 8), "current", ""), (self.basis(5, 50, 8), "older", ""),
                                       ([], "current", ""), (self.basis(6, 9, 3), "current", " \n "),
                                       ([[]] + self.basis(7, 3, 2), "current", "")]:
                path.write_text(self.candidate(basis, layout=layout, gap=gap))
                whole = json.loads(path.read_text())
                for chunk in (1, 2, 7, 1 << 24):
                    payload = read_candidate(path, chunk)
                    self.assertIsNotNone(payload, (layout, chunk))
                    compact = payload.pop("basis")
                    self.assertEqual(payload, {k: v for k, v in whole.items() if k != "basis"})
                    self.assertEqual(basis_digest(compact), self.whole(whole["basis"]))

    def test_candidate_falls_back_to_the_whole_parse(self):
        from scripts.bench.groebner_cli_measure import read_candidate
        good = self.candidate(self.basis(8, 4, 3))
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "out.stdout"
            for text in ['{"kind":"exhausted"}\n', good[:-3], good.replace("]],", "]] ,", 1) + "x",
                         good.replace(',"candidateNanos"', ',"basis":[],"candidateNanos"'),
                         good.replace("[[[", "[[[-", 1), good.replace('"variables":6', '"variables":5'),
                         good.replace('"basis":[[', '"basis":[3,[', 1), good.replace("]],[[", "]],,[[", 1)]:
                path.write_text(text)
                self.assertIsNone(read_candidate(path, 5), text[-60:])

    @staticmethod
    def msolve(basis, n, p, width=40):
        from scripts.oracle.groebner_singular import expression
        texts = [expression([(powers, c) for powers, c in f]) for f in basis]
        body = ",\n".join(texts)
        lines = [body[i:i + width] for i in range(0, len(body), width)]
        return ("#Reduced Groebner basis data\n#---\n"
                f"#field characteristic: {p}\n#variable order:       {', '.join(f'x{i}' for i in range(n))}\n"
                "#monomial order:       graded reverse lexicographical\n"
                f"#length of basis:      {len(basis)} elements sorted by increasing leading monomials\n#---\n"
                "[" + "\n".join(lines) + "]:\n")

    def test_msolve_matches_parse(self):
        from scripts.bench import groebner_comparators as c
        from scripts.bench.groebner_cli_measure import basis_digest
        p, n = 31, 4
        case = {"p": p, "variables": n}
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "out.basis"
            for basis, width in [(self.basis(9, 20, 6, n=n, p=p), 40), (self.basis(10, 3, 2, n=n, p=p), 3),
                                 ([], 10), (self.basis(11, 1, 5, n=n, p=p), 1000)]:
                basis = [f for f in basis if any(c for _, c in f)]
                path.write_text(self.msolve(basis, n, p, width))
                expected, extras = c.parse("msolve", None, path, case, 1)
                compact, streamed = c.msolve_compact(path, n, p)
                self.assertIsInstance(compact, c.CompactBasis)
                self.assertEqual((compact.digest(), streamed), (basis_digest(expected), extras))
            for broken in ["[1*x0^1+]:\n", "[1*x0^1,,1*x1^1]:\n", "1*x0^1]:\n", "[1*x0^1\n"]:
                path.write_text(self.msolve([], n, p).replace("[]:\n", broken).replace(" 0 elements", " 1 elements"))
                with self.assertRaises(Exception) as whole:
                    c.parse("msolve", None, path, case, 1)
                with self.assertRaises(type(whole.exception)) as streamed:
                    c.parse_compact("msolve", None, path, case, 1)
                self.assertEqual(str(streamed.exception), str(whole.exception))

    def test_streamed_runner_holds_much_less_than_one_output(self):
        """Reading and hashing a candidate allocates a small fraction of the whole parse."""
        import tracemalloc
        from scripts.bench.groebner_cli_measure import read_candidate, basis_digest
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "out.stdout"
            path.write_text(self.candidate(self.basis(12, 3000, 30, n=12), n=12))
            tracemalloc.start()
            try:
                json.loads(path.read_text())
                whole = tracemalloc.get_traced_memory()[1]
                tracemalloc.reset_peak()
                tracemalloc.clear_traces()
                start = tracemalloc.get_traced_memory()[0]
                basis_digest(read_candidate(path, 1 << 16)["basis"])
                streamed = tracemalloc.get_traced_memory()[1] - start
            finally:
                tracemalloc.stop()
        # The whole parse holds about nine times the text; the packed basis about 1.6 times.
        self.assertLess(streamed, whole // 5)


class RecordedOutputTests(unittest.TestCase):
    """The streamed readers reproduce the current runner's digests on real outputs.

    `fixtures/groebner-digests/` holds Hex and msolve outputs of small corpus-v3
    inputs from the frame-79 executables, with the `canonical_basis_sha256` the
    whole-parse runner recorded for each."""

    def test_recorded_digests(self):
        from scripts.bench import groebner_comparators as c
        from scripts.bench.groebner_cli_measure import read_candidate, basis_digest
        import lzma
        root = Path(__file__).resolve().parent / "fixtures/groebner-digests"
        expected = json.loads((root / "digests.json").read_text())
        self.assertTrue(expected)
        with tempfile.TemporaryDirectory() as d:
            for name, entry in expected.items():
                path = Path(d) / name
                path.write_bytes(lzma.decompress((root / (name + ".xz")).read_bytes()))
                if entry["arm"] == "hex":
                    payload = read_candidate(path, 4096)
                    self.assertIsNotNone(payload, name)
                    basis = payload["basis"]
                else:
                    basis, _ = c.msolve_compact(path, entry["variables"], entry["p"])
                self.assertIsInstance(basis, c.CompactBasis, name)
                self.assertEqual((basis_digest(basis), len(basis)), (entry["sha256"], entry["polynomials"]), name)


class CaptureTests(unittest.TestCase):
    """Outputs read from pipes are the files the processes would have written."""

    def test_pipe_keeps_the_whole_output(self):
        import hashlib, os, threading
        from scripts.bench.groebner_cli_measure import capture_pipe
        data = ("0123456789abc\r\n" * 300000 + "é\r").encode()
        with tempfile.TemporaryDirectory() as d:
            stops = []
            capture, write = capture_pipe(Path(d) / "out.stdout", 1 << 30, lambda: stops.append(1))
            def writer():
                with os.fdopen(write, "wb") as stream:
                    for i in range(0, len(data), 4099):
                        stream.write(data[i:i + 4099])
            threading.Thread(target=writer).start()
            capture.thread.join()
            self.assertEqual((capture.size, capture.capped, stops), (len(data), False, []))
            self.assertEqual(capture.sha256(), hashlib.sha256(data).hexdigest())
            capture.write()
            self.assertEqual(capture.path.read_bytes(), data)
            with capture.text() as text:
                self.assertEqual(text.read(), capture.path.read_text())

    def test_fifo_sees_every_open_and_ends_without_one(self):
        import os, subprocess
        from scripts.bench.groebner_cli_measure import capture_fifo
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "out.basis"
            for script, expected in [('printf ab > "$0"; printf cd >> "$0"', b"abcd"), ("true", b"")]:
                capture, keeper = capture_fifo(path, 1 << 20, lambda: None)
                subprocess.run(["sh", "-c", script, str(path)], check=True, timeout=30)
                os.close(keeper)
                capture.thread.join(30)
                self.assertFalse(capture.thread.is_alive())
                self.assertEqual(capture.buffer.getvalue(), expected)
                path.unlink()

    def test_output_limit_matches_the_file_limit(self):
        """The cap stops a writer as RLIMIT_FSIZE does: same GNU-time status, same kept bytes."""
        import resource, shutil, signal, subprocess
        from scripts.bench.groebner_cli_measure import capture_pipe, stop_child
        gnu_time, yes = shutil.which("time"), shutil.which("yes")
        if not gnu_time or not yes:
            self.skipTest("needs GNU time and yes")
        cap = 300_000
        with tempfile.TemporaryDirectory() as d:
            command = [gnu_time, "-f", "%M", "-o", str(Path(d) / "rss"), yes, "0123456789"]
            def limited():
                resource.setrlimit(resource.RLIMIT_FSIZE, (cap, cap))
                resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
            with (Path(d) / "file.stdout").open("wb") as stdout:
                filed = subprocess.run(command, stdout=stdout, preexec_fn=limited, timeout=60)
            def no_core():
                resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
            pid = {}
            capture, write = capture_pipe(Path(d) / "pipe.stdout", cap, lambda: stop_child(pid["pid"]))
            proc = subprocess.Popen(command, stdout=write, preexec_fn=no_core)
            pid["pid"] = proc.pid
            import os
            os.close(write)
            proc.wait(60)
            capture.thread.join(60)
            self.assertEqual(filed.returncode, 128 + signal.SIGXFSZ)
            self.assertEqual(proc.returncode, filed.returncode)
            self.assertTrue(capture.capped)
            self.assertEqual(capture.buffer.getvalue(), (Path(d) / "file.stdout").read_bytes())

    def test_recorded_digests_replace_earlier_ones(self):
        from scripts.bench import groebner_comparator_capsule as packer
        with tempfile.TemporaryDirectory() as d:
            root = Path(d)
            packer.record_omitted(root, [(root / "a/x.stdout", "1" * 64), (root / "b.basis", "2" * 64)])
            packer.record_omitted(root, [(root / "a/x.stdout", "3" * 64)])
            self.assertEqual((root / packer.OMITTED).read_text(),
                             f"{'2' * 64}  b.basis\n{'3' * 64}  a/x.stdout\n")


class DiagnosticsTests(unittest.TestCase):
    def test_schedstat_of_the_wrapped_process(self):
        import shutil, subprocess, time
        from scripts.bench.groebner_cli_measure import schedstat
        gnu_time = shutil.which("time")
        if not gnu_time:
            self.skipTest("needs GNU time")
        with tempfile.TemporaryDirectory() as d:
            proc = subprocess.Popen([gnu_time, "-f", "%M", "-o", str(Path(d) / "rss"), "sh", "-c",
                                     "i=0; while [ $i -lt 200000 ]; do i=$((i+1)); done; sleep 30"],
                                    start_new_session=True)
            try:
                sample = None
                for _ in range(100):
                    sample = schedstat(proc.pid)
                    if sample and sample[0] > 0:
                        break
                    time.sleep(0.05)
                self.assertEqual(len(sample), 3)
                self.assertGreater(sample[0], 0)
            finally:
                import os, signal
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
            self.assertIsNone(schedstat(proc.pid))

    def test_cgroup_counters(self):
        from scripts.bench.groebner_cli_measure import cgroup_cpu
        counters = cgroup_cpu()
        if counters is None:
            self.skipTest("no cgroup v2 cpu.stat")
        self.assertIn("usage_usec", counters)
        self.assertTrue(all(isinstance(v, int) for v in counters.values()))
