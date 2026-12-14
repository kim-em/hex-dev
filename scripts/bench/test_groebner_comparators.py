"""mathicgb input rendering, `.gb` parsing and the final interreduction."""
from pathlib import Path
import tempfile
import unittest

from scripts.bench import groebner_comparators as c


class MathicgbTests(unittest.TestCase):
    def test_render(self):
        payload = {"p": 7, "variables": 3, "order": "grevlex",
                   "generators": [[[[2, 0, 1], 3], [[0, 0, 0], 13]], [[[0, 1, 0], 1]], []]}
        self.assertEqual(c.render("mathicgb", payload, 1, {}), "7 3 1\n1 1 1\n3\n3a2c+6\nb\n0\n")

    def test_reducer_by_field(self):
        self.assertEqual(c.mathicgb_reducer(32003, {}), c.MATHICGB_F4)
        self.assertEqual(c.mathicgb_reducer(65521, {}), c.MATHICGB_F4)
        self.assertEqual(c.mathicgb_reducer(2147483647, {}), c.MATHICGB_CLASSIC)
        self.assertEqual(c.mathicgb_reducer(2, {"mathicgb_reducer": 25}), 25)

    def test_parse_signs_and_constants(self):
        polys = c.parse_mathicgb("2\n a2b-3c+1\n -1\n", 3, 7)
        self.assertEqual(polys, [{(2, 1, 0): 1, (0, 0, 1): 4, (0, 0, 0): 1}, {(0, 0, 0): 6}])
        with self.assertRaises(AssertionError):
            c.parse_mathicgb("2\n a\n", 3, 7)
        with self.assertRaises(AssertionError):
            c.parse_mathicgb("1\n d\n", 3, 7)

    def test_interreduce(self):
        # Minimal basis {x0 + x1, x1 - 1} of <x0 + 1, x1 - 1> over F_7.
        basis, changed = c.interreduce([{(1, 0): 1, (0, 1): 1}, {(0, 1): 1, (0, 0): 6}], 7)
        self.assertEqual(sorted(basis), [[((0, 0), 1), ((1, 0), 1)], [((0, 0), 6), ((0, 1), 1)]])
        self.assertEqual(changed, 1)
        with self.assertRaises(AssertionError):
            c.interreduce([{(1, 0): 1}, {(2, 0): 1}], 7)

    def test_unit_ideal_cache_keeps_the_ring(self):
        with tempfile.TemporaryDirectory() as directory:
            gb = Path(directory) / "x.gb"
            gb.write_text("1\n 1\n")
            for n in (2, 3):
                basis, extras = c.parse("mathicgb", None, gb.with_suffix(".basis"),
                                        {"variables": n, "p": 2}, 1)
                self.assertEqual(basis, [[((0,) * n, 1)]])
                self.assertEqual(extras["mathicgb_minimal_size"], 1)
            # The same text over another field is another basis.
            gb.write_text("1\n a-1\n")
            for p in (7, 11):
                basis, _ = c.parse("mathicgb", None, gb.with_suffix(".basis"), {"variables": 1, "p": p}, 1)
                self.assertEqual(basis, [[((0,), p - 1), ((1,), 1)]])

    def test_command_copies_the_input_beside_the_basis(self):
        with tempfile.TemporaryDirectory() as directory:
            source = Path(directory) / "case.ideal"
            source.write_text("32003 2 1\n1 1\n1\na\n")
            basis = Path(directory) / "case-b0-X.basis"
            command = c.command("mathicgb", "mgb", source, basis, 1, {})
            self.assertEqual((Path(directory) / "case-b0-X.ideal").read_text(), source.read_text())
            self.assertEqual(command[:3], ["mgb", "gb", str(Path(directory) / "case-b0-X")])
            self.assertEqual(command[command.index("-reducer") + 1], str(c.MATHICGB_F4))
            self.assertEqual(command[command.index("-threadCount") + 1], "1")


if __name__ == "__main__":
    unittest.main()
