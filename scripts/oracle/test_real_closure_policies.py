"""Rejection checks for exact RootSet policy conformance."""
import copy
from pathlib import Path
import unittest
from scripts.oracle.real_closure_policies import parse_record, verify, verify_shape

FIXTURE = Path(__file__).resolve().parents[2]/"conformance-fixtures/HexRealClosure/policies.jsonl"

class PolicyTests(unittest.TestCase):
    def setUp(self):
        self.rows = [parse_record(s) for s in FIXTURE.read_text().splitlines()]

    def rejects(self, mutate):
        rows = copy.deepcopy(self.rows)
        mutate(rows)
        with self.assertRaises((ValueError, AssertionError)):
            verify(rows)

    def test_valid(self):
        verify(self.rows)

    def test_missing_case(self):
        self.rejects(lambda rows: rows.pop())

    def test_wrong_policy(self):
        self.rejects(lambda rows: rows[11].update(policy=rows[0]["policy"]))

    def test_missing_root(self):
        self.rejects(lambda rows: rows[14]["result"]["output"]["entries"].pop())

    def test_duplicate_root(self):
        self.rejects(lambda rows: rows[29]["result"]["output"]["entries"].append(
            rows[29]["result"]["output"]["entries"][0]))

    def test_wrong_label(self):
        self.rejects(lambda rows: rows[24]["result"]["output"]["entries"][0].update(multiplicity=99))

    def test_missing_all_case(self):
        self.rejects(lambda rows: rows[22]["result"].update(output={"kind":"finite","entries":[]}))

    def test_wrong_input(self):
        self.rejects(lambda rows: rows[25]["result"]["head"].__setitem__(6, [-7,1]))

    def test_reordered_close_roots(self):
        self.rejects(lambda rows: rows[31]["result"]["output"]["entries"].reverse())

    def test_whole_finite_bounds(self):
        self.rejects(lambda rows: rows[31]["result"]["output"]["entries"][0]["root"].update(
            lower=rows[9]["result"]["output"]["entries"][0]["root"]["lower"]))

    def test_missing_derivative_selection(self):
        self.rejects(lambda rows: rows[31]["result"]["output"]["entries"][0]["root"].update(
            indices=[], signs=[]))

    def test_bounded_lost_bounds(self):
        self.rejects(lambda rows: rows[14]["result"]["output"]["entries"][0]["root"].update(lower=[0]))

    def test_bounded_asymmetric_cell(self):
        rows = copy.deepcopy(self.rows)
        rows[14]["result"]["output"]["entries"][-1]["root"]["lower"] = [1, [0, 1]]
        with self.assertRaisesRegex(AssertionError, "subdivided its symmetric initial cell"):
            verify(rows)

    def test_bounded_subdivided_factor(self):
        rows = copy.deepcopy(self.rows)
        rows[14]["result"]["output"]["entries"][2]["root"].update(
            lower=[1, [-2, 1]], upper=[1, [2, 1]])
        with self.assertRaisesRegex(AssertionError, "subdivided one squarefree factor"):
            verify(rows)

    def test_standard_inverse_height_bound(self):
        # Substituting the whole-line result under the standard policy is rejected.
        rows = copy.deepcopy(self.rows)
        rows[8]["result"]["output"] = copy.deepcopy(rows[30]["result"]["output"])
        with self.assertRaisesRegex(AssertionError, "did not use the coefficient-height bound"):
            verify(rows)

    def test_bounded_inverse_height_bound(self):
        # The monic inverse-infinitesimal factor passes only the coefficient-height
        # candidate 2 + 1/epsilon; the wider symmetric cell of 3 + 1/epsilon is not it.
        rows = copy.deepcopy(self.rows)
        root = rows[19]["result"]["output"]["entries"][0]["root"]
        root["lower"] = [1, {"num": [[-1, 1], [-3, 1]], "den": [[0, 1], [1, 1]]}]
        root["upper"] = [1, {"num": [[1, 1], [3, 1]], "den": [[0, 1], [1, 1]]}]
        with self.assertRaisesRegex(AssertionError, "did not use the first accepted Cauchy bound"):
            verify(rows)

    def test_bounded_wrong_bound_for_entire_factor(self):
        rows = copy.deepcopy(self.rows)
        for index in (0, 2):
            rows[14]["result"]["output"]["entries"][index]["root"].update(
                lower=[1, [-2, 1]], upper=[1, [2, 1]])
        with self.assertRaisesRegex(AssertionError, "first accepted Cauchy bound"):
            verify(rows)

    def test_selected_head_with_extra_complex_factor(self):
        rows = copy.deepcopy(self.rows)
        # Same selected real root, interval and multiplicity, but a different
        # monic polynomial: (X²-2)(X²+1), with no additional real roots.
        rows[3]["result"]["output"]["entries"][0]["root"]["head"] = [
            [-2, 1], [0, 1], [-1, 1], [0, 1], [1, 1]]
        with self.assertRaisesRegex(AssertionError, "deflated Yun factor"):
            verify(rows)

    def test_bounded_wrong_head_with_same_first_bound(self):
        rows = copy.deepcopy(self.rows)
        for index, signs in ((0, [-1, 1, -1, 1]), (2, [1, 1, 1, 1])):
            rows[14]["result"]["output"]["entries"][index]["root"].update(
                head=[[-2, 1], [0, 1], [-1, 1], [0, 1], [1, 1]],
                indices=[1, 2, 3, 4], signs=signs)
        verify_shape(rows[14]["result"], rows[14]["policy"], "repeated factors")
        with self.assertRaisesRegex(AssertionError, "deflated Yun factor"):
            verify(rows)

    def test_selected_head_scalar_is_not_the_monic_factor(self):
        rows = copy.deepcopy(self.rows)
        root = rows[14]["result"]["output"]["entries"][0]["root"]
        root["head"] = [[2*n, d] for n, d in root["head"]]
        with self.assertRaisesRegex(AssertionError, "deflated Yun factor"):
            verify(rows)

    def test_bounded_head_missing_same_label_root(self):
        rows = copy.deepcopy(self.rows)
        root = rows[17]["result"]["output"]["entries"][0]["root"]
        root.update(head=[[-1, 1], [1, 1]], indices=[], signs=[])
        verify_shape(rows[17]["result"], rows[17]["policy"], "cut point")
        with self.assertRaisesRegex(AssertionError, "deflated Yun factor"):
            verify(rows)
