"""Reject wrong matched sample inputs, sector choices and method bindings."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import unittest

from scripts.oracle.real_closure_sample_measurements import verify

FIXTURE = Path(__file__).resolve().parents[2] / 'conformance-fixtures/HexRealClosure/sample-measurements.jsonl'


class SampleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = [json.loads(line) for line in FIXTURE.read_text().splitlines()]

    def reject(self, mutate):
        rows = copy.deepcopy(self.rows)
        mutate(rows)
        with self.assertRaises((ValueError, AssertionError, TypeError)):
            verify(rows)

    def test_exact_all_arms(self):
        self.assertEqual(len(verify(self.rows)), 16)

    def test_cli_stdin_matches_file(self):
        script = Path(__file__).with_name('real_closure_sample_measurements.py')
        command = [sys.executable, str(script)]
        piped = subprocess.run(command, input=FIXTURE.read_text(), text=True,
                               capture_output=True, check=True)
        named = subprocess.run(command + [str(FIXTURE)], text=True,
                               capture_output=True, check=True)
        self.assertEqual(piped.stdout, named.stdout)
        self.assertEqual(json.loads(piped.stdout)['verified_arms'], 16)

    def test_changed_input(self):
        self.reject(lambda rows: rows[0]['polynomials'][0][0].__setitem__(1, -3))

    def test_false_signs(self):
        self.reject(lambda rows: rows[0].__setitem__('signs', [-1, 1]))

    def test_negative_sector(self):
        def negative(rows):
            rows[1]['value'][1] *= -1
            rows[1]['value_sign'] = -1
        self.reject(negative)

    def test_wrong_dyadic_work(self):
        self.reject(lambda rows: rows[5].__setitem__('dyadic_cuts', 1))

    def test_missing_infinitesimal(self):
        self.reject(lambda rows: rows[2]['value'][0].__setitem__(0, [1, [], [[0, 1, 1]]]))

    def test_wrong_context_depth(self):
        self.reject(lambda rows: rows[2]['context'].__setitem__(1, 0))

    def test_reordered_arms(self):
        self.reject(lambda rows: rows.reverse())

    def test_missing_arm(self):
        self.reject(lambda rows: rows.pop())

    def test_false_local_signs(self):
        self.reject(lambda rows: rows[3].__setitem__('signs', [1, 1]))

    def test_local_wrong_boundary(self):
        rows = copy.deepcopy(self.rows)
        rows[3]['value'] = [[[0, 2, 1]], 1]
        with self.assertRaisesRegex(Exception, 'lower boundary root'):
            verify(rows)

    def test_boolean_sign(self):
        self.reject(lambda rows: rows[0].__setitem__('value_sign', True))


if __name__ == '__main__':
    unittest.main()
