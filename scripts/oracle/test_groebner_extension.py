"""Adversarial checks for the independent extension-field oracle."""
import copy
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from scripts.oracle.groebner_extension import Field, check_available, check_table, run, validate

FIXTURE = Path(__file__).resolve().parents[2] / "conformance-fixtures/HexGroebner/extension.jsonl"


def records():
    return [json.loads(line) for line in FIXTURE.read_text().splitlines() if line]


class Arithmetic(unittest.TestCase):
    def setUp(self):
        self.gf625 = Field({"name": "gf625", "p": 5, "degree": 4, "modulus": [2, 0, 0, 0, 1]})
        self.aes = Field({"name": "aes", "p": 2, "degree": 8, "modulus": [1, 1, 0, 1, 1, 0, 0, 0, 1]})

    def test_presentation(self):
        self.assertEqual(self.gf625.mul(25, 25), 3)
        self.assertEqual(self.aes.mul(0x53, 0xCA), 1)
        self.assertEqual(self.aes.add(0x53, 0xCA), 0x53 ^ 0xCA)

    def test_parse(self):
        self.assertEqual(self.gf625.parse("(-a3+2a)"), 4 * 125 + 2 * 5)
        self.assertEqual(self.gf625.parse("a^4"), 3)
        self.assertEqual(self.gf625.parse("3"), 3)
        for text in ["system('x')", "a/2", "b"]:
            with self.assertRaises(ValueError):
                self.gf625.parse(text)

    def test_reject_modulus(self):
        for modulus in [[1], [2, 0, 0, 0, 2], [7, 1]]:
            with self.assertRaises(ValueError):
                Field({"name": "bad", "p": 5, "degree": len(modulus) - 1, "modulus": modulus})

    def test_tables(self):
        tables, _ = validate(records())
        for record in tables:
            check_table(record)
        bad = copy.deepcopy(tables[0])
        bad["value"]["mul"][2][3] ^= 1
        with self.assertRaises(ValueError):
            check_table(bad)

    def test_rejects_missing_field_or_system(self):
        for drop in ["gf2^63/", "/twisted"]:
            kept = [r for r in records() if drop not in r["case"]]
            with self.assertRaisesRegex(ValueError, "incomplete extension corpus"):
                validate(kept)

    def test_required_oracle_missing(self):
        with patch("scripts.oracle.groebner_extension.shutil.which", return_value=None):
            with self.assertRaisesRegex(RuntimeError, "required but unavailable"):
                check_available([], required=True)


@unittest.skipUnless(shutil.which("Singular"), "Singular is an if_available oracle")
class IndependentChecks(unittest.TestCase):
    def setUp(self):
        _, cases = validate(records())
        self.cases = [r for r in cases if r["case"].endswith("/twisted")]
        self.binary = shutil.which("Singular")

    def test_accepts_fixture(self):
        self.assertEqual(run(self.cases, self.binary), len(self.cases))

    def test_rejects_corruption(self):
        for key in ["basis", "remainder"]:
            bad = copy.deepcopy(self.cases)
            target = bad[0]["value"][key]
            polynomial = target[0] if key == "basis" else target
            if not polynomial:
                polynomial.append([[1] * bad[0]["value"]["variables"], 1])
            else:
                polynomial[-1][1] = 1 + polynomial[-1][1] % 2
            with tempfile.TemporaryDirectory() as directory, \
                    patch("scripts.oracle.groebner_extension.Path", return_value=Path(directory)):
                with self.assertRaises(ValueError):
                    run(bad, self.binary)


if __name__ == "__main__":
    unittest.main()
