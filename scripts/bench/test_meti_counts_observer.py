"""Check region accounting and argument forwarding with a minimal C stub.

The stub checks the observer's protocol, not the Lean runtime ABI. A real
instrumented producer build and capture must still validate that boundary.
"""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest


class ObserverTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cc = shutil.which('cc')
        if cc is None:
            raise unittest.SkipTest('host C compiler unavailable')
        cls.temporary = tempfile.TemporaryDirectory()
        root = Path(cls.temporary.name)
        (root / 'lean').mkdir()
        (root / 'lean/lean.h').write_text('''typedef void lean_object;
static inline const char *lean_string_cstr(lean_object *s) { return (const char *)s; }
''')
        observer = Path(__file__).parent / 'ffi/meti_counts.c'
        source = root / 'probe.c'
        source.write_text('''#define HEX_METI_KINDS "first", "second"
#include ''' + json.dumps(str(observer.resolve())) + '''
#include <stdlib.h>
static unsigned writes, forwards;
static void *a = (void *)1, *b = (void *)2, *c = (void *)3;
lean_object *__real_lean_io_prim_handle_put_str(lean_object *h, lean_object *s) {
    if (h != a) abort();
    writes++;
    return s;
}
lean_object *__real_lean_nat_gcd(lean_object *x, lean_object *y) {
    if (x != a || y != b) abort();
    forwards++;
    return x;
}
void __real___gmpz_gcd(void *g, const void *x, const void *y) {
    if (g != c || x != a || y != b) abort();
    forwards++;
}
void __real___gmpz_gcdext(void *g, void *s, void *t, const void *x, const void *y) {
    if (g != c || s != a || t != b || x != a || y != b) abort();
    forwards++;
}
static void marker(char *s) {
    if (__wrap_lean_io_prim_handle_put_str(a, s) != s) abort();
}
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    hex_meti_count(0); /* inactive work must not be counted */
    if (__wrap_lean_nat_gcd(a, b) != a) abort();
    if (strcmp(argv[1], "no-begin") != 0) marker("METI BEGIN\\n");
    if (strcmp(argv[1], "duplicate") == 0) marker("METI BEGIN\\n");
    hex_meti_count(0);
    hex_meti_count(0);
    hex_meti_count(1);
    if (strcmp(argv[1], "unknown") == 0) hex_meti_count(999);
    if (strcmp(argv[1], "overflow") == 0) {
        counts[0] = UINT64_MAX;
        hex_meti_count(0);
    }
    if (__wrap_lean_nat_gcd(a, b) != a) abort();
    __wrap___gmpz_gcd(c, a, b);
    __wrap___gmpz_gcdext(c, a, b, a, b);
    if (strcmp(argv[1], "no-end") != 0) marker("METI END\\n");
    hex_meti_count(0);
    if (__wrap_lean_nat_gcd(a, b) != a) abort();
    printf("{\\"writes\\":%u,\\"forwards\\":%u}\\n", writes, forwards);
    return 0;
}
''')
        cls.binary = root / 'probe'
        subprocess.run([cc, '-std=c11', '-I', str(root), str(source), '-o', str(cls.binary)],
                       check=True, capture_output=True, text=True)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def run_probe(self, mode):
        result = subprocess.run([str(self.binary), mode], check=True, capture_output=True, text=True)
        lines = [line.removeprefix('METI COUNTERS ') for line in result.stderr.splitlines()
                 if line.startswith('METI COUNTERS ')]
        return [json.loads(line) for line in lines], json.loads(result.stdout)

    def test_bounded_counts_and_forwarding(self):
        rows, forwarded = self.run_probe('normal')
        self.assertEqual(forwarded, dict(writes=2, forwards=5))
        self.assertEqual(rows, [dict(schema=1, valid=True, counts=dict(first=2, second=1),
                                     lean_nat_gcd=1, gmp_gcd=1, gmp_gcdext=1)])

    def test_invalid_regions_and_counts(self):
        for mode in ['no-begin', 'duplicate', 'unknown', 'overflow']:
            with self.subTest(mode=mode):
                rows, _ = self.run_probe(mode)
                self.assertEqual(len(rows), 1)
                self.assertFalse(rows[0]['valid'])

    def test_missing_end_produces_no_completed_record(self):
        rows, _ = self.run_probe('no-end')
        self.assertEqual(rows, [])



class OperandSizeTests(unittest.TestCase):
    """The tower-table observer records GMP operand bit sizes only inside the
    counted region and forwards every argument once."""

    @classmethod
    def setUpClass(cls):
        cc = shutil.which('cc')
        if cc is None:
            raise unittest.SkipTest('host C compiler unavailable')
        cls.temporary = tempfile.TemporaryDirectory()
        root = Path(cls.temporary.name)
        (root / 'lean').mkdir()
        (root / 'lean/lean.h').write_text('''typedef void lean_object;
static inline const char *lean_string_cstr(lean_object *s) { return (const char *)s; }
''')
        from scripts.bench import real_closure_tables
        # Forwarding stubs, in their own translation unit, with the signatures
        # the observer declares for each real entry point.
        shapes = {
            'void {}(void *r, const void *a, const void *b)':
                ['add', 'sub', 'mul', 'divexact', 'tdiv_q', 'tdiv_r', 'and', 'ior', 'xor', 'gcd'],
            'void {}(void *r, const void *a, unsigned long b)':
                ['add_ui', 'sub_ui', 'mul_ui', 'pow_ui', 'mul_2exp', 'tdiv_q_2exp',
                 'fdiv_q_2exp', 'fdiv_r_2exp'],
            'void {}(void *r, const void *a, long b)': ['mul_si'],
            'void {}(void *q, void *r, const void *a, const void *b)': ['tdiv_qr'],
            'void {}(void *r, const void *a, const void *e, const void *m)': ['powm'],
            'void {}(void *g, void *s, void *t, const void *a, const void *b)': ['gcdext'],
        }
        returning = {
            'unsigned long {}(void *q, const void *a, unsigned long b)': ('tdiv_q_ui', 7),
            'int {}(const void *a, const void *b)': ('cmp', -1),
            'int {}(const void *a, long b)': ('cmp_si', 1),
            'int {}(const void *a, unsigned long b)': ('cmp_ui', 0),
        }
        lines = ['unsigned forwards;']
        for shape, names in shapes.items():
            lines += [shape.format(f'__real___gmpz_{n}') + ' { forwards++; }' for n in names]
        for shape, (name, value) in returning.items():
            lines.append(shape.format(f'__real___gmpz_{name}') +
                         f' {{ forwards++; return {value}; }}')
        stubbed = {f'__gmpz_{n}' for names in shapes.values() for n in names}
        stubbed |= {f'__gmpz_{name}' for name, _ in returning.values()}
        assert stubbed == set(real_closure_tables.GMP_WRAPPED)
        lines += ['void *__real_lean_io_prim_handle_put_str(void *h, void *s) { return s; }',
                  'void *__real_lean_nat_gcd(void *x, void *y) { return x; }']
        stubs = root / 'stubs.c'
        stubs.write_text('\n'.join(lines) + '\n')
        observer = Path(__file__).parent / 'ffi/tables_counts.c'
        source = root / 'probe.c'
        source.write_text('#define HEX_METI_KINDS "first"\n#include ' +
                          json.dumps(str(observer.resolve())) + '''
extern unsigned forwards;
int main(void) {
    mp_limb_t big[2] = {5, 1}, small[1] = {((mp_limb_t)1 << 63) | 1};
    __mpz_struct a = {2, -2, big}, b = {1, 1, small}, zero = {1, 0, small}, r = {0, 0, 0};
    __wrap___gmpz_mul(&r, &a, &b); /* inactive: not recorded */
    __wrap_lean_io_prim_handle_put_str(0, "METI BEGIN\\n");
    __wrap___gmpz_mul(&r, &a, &b);
    __wrap___gmpz_add_ui(&r, &zero, 3);
    __wrap___gmpz_gcd(&r, &b, &b);
    if (__wrap___gmpz_tdiv_q_ui(&r, &a, 1000) != 7) return 1;
    if (__wrap___gmpz_cmp_si(&a, -5) != 1) return 1;
    if (__wrap___gmpz_cmp(&a, &b) != -1) return 1;
    __wrap___gmpz_mul_2exp(&r, &b, 1000);
    __wrap_lean_io_prim_handle_put_str(0, "METI END\\n");
    __wrap___gmpz_add(&r, &a, &a); /* after the region: not recorded */
    printf("%u\\n", forwards);
    return 0;
}
''')
        cls.binary = root / 'probe'
        subprocess.run([cc, '-std=c11', '-I', str(root), '-o', str(cls.binary), str(source),
                        str(stubs)], check=True)

    @classmethod
    def tearDownClass(cls):
        cls.temporary.cleanup()

    def test_sizes_inside_the_region(self):
        result = subprocess.run([str(self.binary)], check=True, capture_output=True, text=True)
        self.assertEqual(result.stdout.strip(), '9')
        lines = [line.removeprefix('METI OPERANDS ') for line in result.stderr.splitlines()
                 if line.startswith('METI OPERANDS ')]
        self.assertEqual(len(lines), 1)
        record = json.loads(lines[0])
        self.assertTrue(record['valid'])
        families = record['families']
        self.assertEqual(families['mul'], dict(calls=1, operands=2, max_bits=65,
                                               histogram={'64': 1, '128': 1}))
        # A word operand is recorded with the integer operand; a shift count is not.
        self.assertEqual(families['add'], dict(calls=1, operands=2, max_bits=2,
                                               histogram={'0': 1, '2': 1}))
        self.assertEqual(families['div'], dict(calls=1, operands=2, max_bits=65,
                                               histogram={'16': 1, '128': 1}))
        self.assertEqual(families['cmp'], dict(calls=2, operands=4, max_bits=65,
                                               histogram={'4': 1, '64': 1, '128': 2}))
        self.assertEqual(families['shift'], dict(calls=1, operands=1, max_bits=64,
                                                 histogram={'64': 1}))
        self.assertEqual(families['gcd'], dict(calls=1, operands=2, max_bits=64,
                                               histogram={'64': 2}))
        self.assertEqual(families['pow']['calls'], 0)


class TowerTableExerciseTests(unittest.TestCase):
    """Every tower-table counter kind names runs that exercise its path, and a
    capture in which one of them reads zero is rejected."""

    @classmethod
    def setUpClass(cls):
        from scripts.bench import real_closure_tables
        cls.tables = real_closure_tables

    def test_every_kind_is_exercised_by_a_known_run(self):
        tables = self.tables
        self.assertEqual(set(tables.EXERCISED), set(tables.KINDS))
        known = set(tables.CASES) | set(tables.EXTRA_RUNS)
        for kind, runs in tables.EXERCISED.items():
            with self.subTest(kind=kind):
                self.assertTrue(runs)
                self.assertLessEqual(set(runs), known)

    def test_every_worker_is_classified(self):
        from scripts.bench import meti_counts
        saved = meti_counts.WORKERS, meti_counts.KINDS
        meti_counts.WORKERS, meti_counts.KINDS = self.tables.WORKERS, self.tables.KINDS
        try:
            for name, kind in self.tables.WORKERS.items():
                with self.subTest(worker=name):
                    specialized = f'lp_Hex_{name}___at___00Hex_Caller_spec__3'
                    self.assertEqual(meti_counts.classify(f'lp_Hex_{name}'), kind)
                    self.assertEqual(meti_counts.classify(specialized), kind)
        finally:
            meti_counts.WORKERS, meti_counts.KINDS = saved

    def test_a_zero_exercised_counter_is_reported(self):
        tables = self.tables
        runs = sorted({run for runs in tables.EXERCISED.values() for run in runs})
        operands = {family: dict(calls=1) for family in tables.OPERAND_FAMILIES}
        rows = [dict(case=run, counters=dict(counts=dict.fromkeys(tables.KINDS, 1),
                                             operands=operands))
                for run in runs]
        self.assertEqual(tables.unexercised(rows), [])
        rows[0]['counters']['counts'] = dict.fromkeys(tables.KINDS, 0)
        missing = tables.unexercised(rows)
        self.assertTrue(missing)
        self.assertTrue(all(run == runs[0] for _, run in missing))
        self.assertIn((next(k for k, r in tables.EXERCISED.items() if runs[0] in r), runs[0]),
                      missing)
        self.assertTrue(tables.unexercised([r for r in rows[1:]]))
        rows[0]['counters']['counts'] = dict.fromkeys(tables.KINDS, 1)
        self.assertEqual(tables.unexercised(rows), [])
        distinct = next(r for r in rows if r['case'] == 'distinct10')
        distinct['counters']['operands'] = dict(operands, mul=dict(calls=0))
        self.assertEqual(tables.unexercised(rows), [('mul', 'distinct10')])



class CountsCommandTests(unittest.TestCase):
    """`counts --cases` applies the nonzero check to the requested runs."""

    def capture(self, value, cases):
        from argparse import Namespace
        from unittest import mock
        from scripts.bench import real_closure_tables as tables
        root = Path(self.temporary.name)
        ordinary = root / 'ordinary-binary'
        ordinary.write_text('#!/bin/sh\necho record\n')
        ordinary.chmod(0o755)
        counters = dict(schema=1, valid=True, counts=dict.fromkeys(tables.KINDS, value))
        operands = dict(schema=1, valid=True, families={
            family: dict(calls=value, operands=value, max_bits=0, histogram={})
            for family in tables.OPERAND_FAMILIES})
        diagnostic = root / f'diagnostic-{value}'
        diagnostic.write_text("#!/bin/sh\necho record\nprintf '%s\\n' 'METI BEGIN' 'METI END' "
                              f"'METI COUNTERS {json.dumps(counters)}' "
                              f"'METI OPERANDS {json.dumps(operands)}' >&2\n")
        diagnostic.chmod(0o755)

        def build(destination, log, copied):
            log.record['missing_kinds'] = []
            return diagnostic

        destination = root / f'capture-{value}-{cases}'
        with mock.patch.object(tables, 'BINARY', ordinary), \
                mock.patch.object(tables, 'build_counts', build), \
                mock.patch.object(tables, 'provenance',
                                  lambda dirty_ok: dict(binary_sha256=tables.digest(ordinary))):
            try:
                tables.counts(Namespace(destination=destination, cases=cases, whole=False,
                                        dirty_ok=True))
                failed = False
            except SystemExit:
                failed = True
        return failed, json.loads((destination / 'manifest.json').read_text())

    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()

    def tearDown(self):
        self.temporary.cleanup()

    def test_requested_runs_are_checked(self):
        failed, manifest = self.capture(0, 'distinct10')
        self.assertTrue(failed)
        self.assertEqual(manifest['status'], 'failed')
        self.assertTrue(manifest['unexercised'])
        self.assertTrue(all(run == 'distinct10' for _, run in manifest['unexercised']))
        self.assertIn(['cmp', 'distinct10'], manifest['unexercised'])

    def test_nonzero_requested_runs_pass(self):
        failed, manifest = self.capture(1, 'distinct10')
        self.assertFalse(failed)
        self.assertEqual(manifest['status'], 'completed')
        self.assertEqual(manifest['unexercised'], [])

    def test_a_case_named_by_no_kind_is_not_failed(self):
        failed, manifest = self.capture(0, 'realcount0')
        self.assertFalse(failed)
        self.assertEqual(manifest['unexercised'], [])


if __name__ == '__main__':
    unittest.main()
