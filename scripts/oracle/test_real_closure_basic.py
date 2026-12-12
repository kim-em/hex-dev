"""The recorded paper operations must retain their exact source semantics."""
import copy
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.oracle.real_closure_basic import parse_record, verify
from scripts.oracle.common import OracleMismatch


class BasicTests(unittest.TestCase):
    def setUp(self):
        path = Path(__file__).resolve().parents[2] / 'conformance-fixtures/HexRealClosure/basic.jsonl'
        self.rows = [parse_record(line) for line in path.read_text().splitlines() if line.strip()]

    def reject(self, change):
        rows = copy.deepcopy(self.rows)
        change(rows)
        with self.assertRaises((ValueError, OracleMismatch)):
            verify(rows)

    def test_original_reciprocal_uses_original_integer(self):
        self.reject(lambda rows: rows[1].__setitem__('original_bound', rows[1]['bound']))

    def test_actual_source_operations(self):
        self.assertEqual(verify(self.rows), 25)

    def test_root_order_and_multiplicity(self):
        self.reject(lambda rows: rows[0]['roots'].reverse())
        self.reject(lambda rows: rows[0]['multiplicities'].__setitem__(1, 2))
        self.reject(lambda rows: rows[1].__setitem__('multiplicity', 2))
        self.reject(lambda rows: rows[1].__setitem__('multiplicity', True))

    def test_coupled_selected_embedding(self):
        def change(rows):
            # Change both the root descriptor and its owning context.
            rows[0]['roots'][1][1][0][1] = -3
            rows[0]['context'][2][0] = copy.deepcopy(rows[0]['roots'][1])
        self.reject(change)
        self.reject(lambda rows: rows[1]['context'].__setitem__(1, 0))
        self.reject(lambda rows: rows[1]['parent'][2].clear())

    def test_arithmetic_and_signs(self):
        self.reject(lambda rows: rows[0]['values'].reverse())
        self.reject(lambda rows: rows[1]['signs'].__setitem__(2, -1))
        self.reject(lambda rows: rows[1]['values'].__setitem__(2, []))
        self.reject(lambda rows: rows[1]['bound'].__setitem__(1, -1))

    def test_original_ex2_comparisons(self):
        self.reject(lambda rows: rows[1].__setitem__('ratio', rows[1]['parameter']))
        self.reject(lambda rows: rows[1]['signs'].__setitem__(5, -1))
        self.reject(lambda rows: rows[1]['signs'].__setitem__(6, 1))
        self.reject(lambda rows: rows[2]['context'].__setitem__(1, 1))
        self.reject(lambda rows: rows[2]['signs'].__setitem__(3, 1))
        self.reject(lambda rows: rows[2]['values'].reverse())

    def test_successive_retains_live_cubic(self):
        self.reject(lambda rows: rows[2]['context'][2].pop())
        self.reject(lambda rows: rows[2]['transported_values'].reverse())
        self.reject(lambda rows: rows[2]['transported_signs'].__setitem__(0, -1))
        def changed_root(rows):
            rows[2]['context'][2][1][4:6] = [[1], [-1]]
        self.reject(changed_root)

    def test_parameter_and_full_transport(self):
        def parameter(rows):
            rows[1]['parameter'][0][0][1][1][1] = 2
        def negative_generator(rows):
            value = rows[1]['transported_values'][0]
            value[0][1][1][0][1] = -1
            value[1] = -1
            rows[1]['transported_signs'][0] = -1
        def integer_bound(rows):
            rows[1]['bound'][0][0][1][1][1] = -(10**26)
        self.reject(parameter)
        self.reject(negative_generator)
        self.reject(integer_bound)
        self.reject(lambda rows: rows[1]['transported_values'].__setitem__(1, []))
        self.reject(lambda rows: rows[1]['head'].__setitem__(1, rows[1]['transported_values'][0]))
        self.reject(lambda rows: rows[1]['context'][2].reverse())
        def thom(rows):
            rows[0]['roots'][1][4:6] = [[1],[-1]]
        self.reject(thom)

    def test_transported_descriptor(self):
        # Each alternative still uniquely selects positive sqrt(2). Change
        # both copies so rejection must come from the transport comparison.
        def endpoint(frame):
            frame[3] = [2]
        def thom(frame):
            frame[4:6] = [[1], [1]]
        def polynomial(frame):
            frame[1] = [[1, [[0, -4, 1]], [[0, 1, 1]]],
                        [1, [], [[0, 1, 1]]],
                        [1, [[0, 2, 1]], [[0, 1, 1]]]]
        for change, message in [
                (endpoint, 'changed transported endpoint'),
                (thom, 'changed transported Thom data'),
                (polynomial, 'changed transported defining polynomial')]:
            with self.subTest(message=message):
                rows = copy.deepcopy(self.rows)
                change(rows[1]['parent'][2][0])
                rows[1]['context'][2][0] = copy.deepcopy(rows[1]['parent'][2][0])
                with self.assertRaisesRegex(ValueError, message):
                    verify(rows)

    def test_paper_example_3(self):
        self.reject(lambda rows: rows[3]['roots'].reverse())
        self.reject(lambda rows: rows[3]['roots'].pop())
        self.reject(lambda rows: rows[3]['multiplicities'].__setitem__(0, 2))
        self.reject(lambda rows: rows[3]['third_derivative_signs'].__setitem__(1, 1))
        self.reject(lambda rows: rows[3]['third_derivative_signs'].__setitem__(0, True))
        self.reject(lambda rows: rows[3]['roots'][0].append([1]))
        self.reject(lambda rows: rows[3]['head'].__setitem__(0, rows[3]['head'][2]))
        def swap_thom(rows):
            # Select the other positive root with the middle root's descriptor.
            rows[3]['roots'][1][5] = copy.deepcopy(rows[3]['roots'][2][5])
        self.reject(swap_thom)

    def test_literals_and_source_noncoverage(self):
        for value in [True, None, '0', {}]:
            self.reject(lambda rows, value=value: rows[0]['context'].__setitem__(1, value))
        self.reject(lambda rows: rows[4]['cases'].pop())
        self.reject(lambda rows: rows[4]['cubic_coefficients'].__setitem__(0, '-3'))
        self.reject(lambda rows: rows[4].__setitem__('comparison', 'epsilon < 1'))
        self.reject(lambda rows: rows[0]['signs'].__setitem__(0, True))
        for text in ['{"x":1,"x":2}', '[1.0]', '[NaN]']:
            with self.assertRaises(ValueError):
                parse_record(text)


if __name__ == '__main__':
    unittest.main()
