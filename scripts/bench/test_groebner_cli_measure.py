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
