#!/usr/bin/env python3
"""Independent extension-field oracle for the generic Gröbner adapter route.

Every field is an explicit presentation F_p[a]/(f(a)). A certificate code
c = sum(d_i * p^i) with digits 0 <= d_i < p denotes sum(d_i * a^i); for the
packed characteristic-two fields these digits are the bits of the word. The
oracle reads only the recorded characteristic and defining polynomial.

Arithmetic tables of small fields are recomputed here by polynomial arithmetic
modulo f. Reduced bases and normal forms are recomputed by Singular in the ring
(p,a) with minpoly f(a) and orders lp, Dp, dp; Singular is `if_available` by
default and required with --require-oracles or HEX_REQUIRE_ORACLES=1. Every
coefficient and exponent of each reduced basis and normal form is compared,
ignoring only the order of basis elements and of printed terms.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.oracle.common import write_failure

ORDERS = {"lex": "lp", "grlex": "Dp", "grevlex": "dp"}
# The committed inventory (`ExtensionFixtures.fields`, `.systems`): a corpus that
# silently loses a field, a system or a table is incomplete.
FIELDS = {"gfq5^4", "gfq3^2", "gfq7^3", "gfq2^4", "gf2^3", "gf2^8", "gf2^16", "gf2^63",
          "gf2poly^4", "gf2poly^64", "gf2poly^128"}
SYSTEMS = {"pair", "twisted", "cyclic3", "line", "positive", "unit", "empty", "duplicates"}
TABLES = 4


class Field:
    def __init__(self, record):
        self.p = record["p"]
        self.modulus = record["modulus"]
        self.degree = record["degree"]
        if len(self.modulus) != self.degree + 1 or self.modulus[-1] != 1 or self.degree < 1:
            raise ValueError(f"{record['name']}: modulus is not monic of the recorded degree")
        if any(not 0 <= c < self.p for c in self.modulus):
            raise ValueError(f"{record['name']}: modulus coefficients out of range")
        self.size = self.p ** self.degree

    def digits(self, code):
        if not 0 <= code < self.size:
            raise ValueError(f"code {code} out of range")
        return [(code // self.p ** i) % self.p for i in range(self.degree)]

    def code(self, digits):
        return sum(d * self.p ** i for i, d in enumerate(digits))

    def reduce(self, coefficients):
        c = [x % self.p for x in coefficients]
        for i in range(len(c) - 1, self.degree - 1, -1):
            top = c[i]
            if top:
                for j, m in enumerate(self.modulus):
                    c[i - self.degree + j] = (c[i - self.degree + j] - top * m) % self.p
        return (c + [0] * self.degree)[:self.degree]

    def add(self, a, b):
        return self.code([(x + y) % self.p for x, y in zip(self.digits(a), self.digits(b))])

    def neg(self, a):
        return self.code([-x % self.p for x in self.digits(a)])

    def mul(self, a, b):
        x, y = self.digits(a), self.digits(b)
        product = [0] * (2 * self.degree)
        for i, u in enumerate(x):
            for j, v in enumerate(y):
                product[i + j] += u * v
        return self.code(self.reduce(product))

    def singular(self, code):
        terms = [f"{d}*a^{i}" for i, d in enumerate(self.digits(code)) if d]
        return "(" + "+".join(terms) + ")" if terms else "0"

    def minpoly(self):
        return "+".join(f"{c}*a^{i}" for i, c in enumerate(self.modulus) if c)

    def parse(self, text):
        """Parse a printed Singular coefficient in `a`; never evaluate it."""
        text = re.sub(r"\s+", "", text).replace("(", "").replace(")", "")
        if not re.fullmatch(r"[0-9a^*+/-]+", text) or "/" in text:
            raise ValueError(f"unexpected coefficient syntax: {text}")
        coefficients = [0] * (self.degree + 1)
        for term in re.findall(r"[+-]?[^+-]+", text):
            sign = -1 if term.startswith("-") else 1
            term = term.lstrip("+-")
            match = re.fullmatch(r"(\d*)\*?(?:a(?:\^?(\d+))?)?", term)
            if not match or not term:
                raise ValueError(f"unexpected coefficient term: {term}")
            scalar = int(match[1]) if match[1] else 1
            power = 0 if "a" not in term else int(match[2] or 1)
            if power >= len(coefficients):
                coefficients += [0] * (power + 1 - len(coefficients))
            coefficients[power] += sign * scalar
        return self.code(self.reduce(coefficients))


def check_table(record):
    value = record["value"]
    field = Field(value["field"])
    codes = range(field.size)
    if len(value["neg"]) != field.size or len(value["inv"]) != field.size - 1 or \
            any(len(value[op]) != field.size or any(len(row) != field.size for row in value[op])
                for op in ("add", "mul")):
        raise ValueError(f"{record['case']}: table dimensions differ from the field size")
    for a in codes:
        if value["neg"][a] != field.neg(a):
            raise ValueError(f"{record['case']}: negation of {a}")
        for b in codes:
            if value["add"][a][b] != field.add(a, b) or value["mul"][a][b] != field.mul(a, b):
                raise ValueError(f"{record['case']}: arithmetic of {a}, {b}")
    for a, inverse in zip(range(1, field.size), value["inv"]):
        if field.mul(a, inverse) != 1:
            raise ValueError(f"{record['case']}: inverse of {a}")


def expression(field, terms):
    return "+".join(field.singular(c) + "".join(f"*x{i}^{e}" for i, e in enumerate(powers) if e)
                    for powers, c in terms) or "0"


def canonical(basis):
    return sorted(sorted((tuple(powers), c) for powers, c in f) for f in basis)


def run(records, binary):
    commands = ["option(redSB);", "ring host=0,t,dp;", "int k;", "int j;"]
    for i, record in enumerate(records):
        value = record["value"]
        field = Field(value["field"])
        names = ",".join(f"x{k}" for k in range(value["variables"]))
        inputs = ",".join(expression(field, f) for f in value["generators"]) or "0"
        commands += [
            f"ring r=({field.p},a),({names}),{ORDERS[value['order']]};",
            f"minpoly={field.minpoly()};",
            f"ideal I={inputs};", "ideal B=interred(std(I));", "poly g;",
            f"poly t={expression(field, value['target'])};",
            f'print("CASE {i}");',
            'for(k=1;k<=ncols(B);k++){if(B[k]!=0){g=B[k]/leadcoef(B[k]);print("POLY");'
            'for(j=1;j<=size(g);j++){print("TERM "+string(leadexp(g[j]))+" "+string(leadcoef(g[j])));}}}',
            'g=reduce(t,std(I));print("REMAINDER");',
            'for(j=1;j<=size(g);j++){print("TERM "+string(leadexp(g[j]))+" "+string(leadcoef(g[j])));}',
            'print("END");', "setring host;", "kill r;"]
    commands.append("quit;")
    result = subprocess.run([binary, "-q", "--no-rc"], input="\n".join(commands) + "\n", text=True,
                            capture_output=True, timeout=600, check=True)
    if result.stderr:
        raise ValueError(f"Singular diagnostics: {result.stderr}")
    observed, current, target = {}, None, None
    for line in result.stdout.splitlines():
        if line.startswith("CASE "):
            current = int(line[5:])
            if current in observed:
                raise ValueError("duplicate Singular case")
            observed[current] = {"basis": [], "remainder": []}
            target = None
        elif line == "POLY" and current is not None:
            observed[current]["basis"].append([])
            target = observed[current]["basis"][-1]
        elif line == "REMAINDER" and current is not None:
            target = observed[current]["remainder"]
        elif line.startswith("TERM ") and target is not None:
            value = records[current]["value"]
            _, exponents, coefficient = line.split(" ", 2)
            powers = [int(e) for e in exponents.split(",")]
            if len(powers) != value["variables"]:
                raise ValueError(f"unexpected exponent vector: {exponents}")
            target.append((powers, Field(value["field"]).parse(coefficient)))
        elif line == "END" and current is not None:
            current, target = None, None
        elif line.strip():
            raise ValueError(f"unexpected Singular output: {line}")
    if current is not None:
        raise ValueError("truncated Singular output")
    for i, record in enumerate(records):
        value = record["value"]
        if i not in observed:
            raise ValueError(f"missing Singular case {record['case']}")
        expected = observed[i]
        if any(not f for f in value["basis"]):
            raise ValueError(f"{record['case']}: reduced basis contains the zero polynomial")
        for key, lean, oracle in [
                ("basis", canonical(value["basis"]), canonical(expected["basis"])),
                ("remainder", sorted((tuple(e), c) for e, c in value["remainder"]),
                 sorted((tuple(e), c) for e, c in expected["remainder"]))]:
            if lean != oracle:
                path = write_failure(Path("conformance-failures"), library="HexGroebner",
                                     profile="oracle", seed=0, case_id=record["case"],
                                     kind="extension", input_record=record, lean_output=lean,
                                     oracle_output=oracle, oracle_name="Singular",
                                     oracle_version="see executable --version",
                                     diff=f"different {key}")
                raise ValueError(f"{record['case']}: different {key}; replay: {path}")
        if value["member"] != (not value["remainder"]):
            raise ValueError(f"{record['case']}: membership disagrees with the normal form")
    return len(records)


def validate(records):
    tables, cases, seen = [], [], set()
    for record in records:
        if not isinstance(record, dict) or record.get("kind") != "result" or \
                record.get("lib") != "HexGroebner" or record.get("op") not in ("extension", "extension-table"):
            raise ValueError("invalid extension record header")
        if record["case"] in seen:
            raise ValueError(f"duplicate case: {record['case']}")
        seen.add(record["case"])
        (tables if record["op"] == "extension-table" else cases).append(record)
    fields = {r["value"]["field"]["name"] for r in cases}
    arithmetics = {r["value"]["field"]["arithmetic"] for r in cases}
    characteristics = {r["value"]["field"]["p"] % 2 for r in cases}
    if arithmetics != {"extension", "binary", "polynomial"} or characteristics != {0, 1}:
        raise ValueError("corpus must cover odd and even characteristic and every arithmetic")
    systems = {r["case"].rsplit("/", 1)[1] for r in cases}
    combinations = {(r["value"]["field"]["name"], r["value"]["order"], r["case"].rsplit("/", 1)[1])
                    for r in cases}
    if fields != FIELDS or systems != SYSTEMS or len(tables) != TABLES or \
            len(cases) != len(combinations) or \
            combinations != {(f, o, s) for f in fields for o in ORDERS for s in systems}:
        raise ValueError("incomplete extension corpus")
    return tables, cases


def check_available(cases, required=False):
    binary = shutil.which("Singular")
    if binary is None:
        if required or os.environ.get("HEX_REQUIRE_ORACLES") == "1":
            raise RuntimeError("Singular required but unavailable")
        print("SKIP: Singular unavailable (if_available oracle)")
        return
    print(f"OK: {run(cases, binary)} extension-field bases and normal forms match Singular")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", type=Path)
    parser.add_argument("--require-oracles", action="store_true")
    args = parser.parse_args()
    records = [json.loads(line) for line in
               (args.check.read_text() if args.check else sys.stdin.read()).splitlines() if line]
    tables, cases = validate(records)
    for record in tables:
        check_table(record)
    print(f"OK: {len(tables)} field tables match the defining polynomials")
    check_available(cases, args.require_oracles)


if __name__ == "__main__":
    main()
