#!/usr/bin/env python3
"""Check HexCAD quantifier eliminations with pinned Z3.

Pin: z3-solver 4.15.4.0 and numeric runtime version (4, 15, 4, 0).

Each record carries a prenex formula (free arity, quantifier prefix, matrix
over `x0, x1, ...` with binders after the free coordinates in prefix order)
and Lean's quantifier-free answer `psi`, with Collins', McCallum's and
Lazard's operators requested (`requested`; `operator` is the operator that
produced the answer after any fallback). Every committed case has a
reference answer in `reference` below, derived by hand or taken from the
literature for that case, never from Lean's output. The contract, uniform
over all records:

1. Lean returned an answer (a failure status is a failure), from the
   requested operator or, where `FALLBACK` records a hand-derived fallback,
   from Collins'; every committed case appears under every request.
2. Z3 proves `psi` equivalent to the reference answer: `psi xor ref` is
   unsatisfiable in quantifier-free nonlinear real arithmetic (nlsat).
3. Z3 is also asked whether `exists free. phi xor psi` is satisfiable, with
   the quantified formula `phi` rebuilt from the original input. Z3's
   quantified procedures return `unknown` on some of these small instances
   (for example `exists x > 0. forall y. y^2 != x or y >= 0`); the outcome is
   counted in the summary, and `sat` is a failure.

Mode: `if_available`. A missing `z3` import is a SKIP unless
`HEX_REQUIRE_ORACLES=1`.
"""

from __future__ import annotations

import argparse
from importlib.metadata import version
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.oracle.common import OracleMismatch, write_failure  # noqa: E402

VERSION = "z3-solver 4.15.4.0"
DEFAULT = ROOT / "conformance-fixtures/HexCAD/qe.jsonl"
OPERATORS = ("collins", "mccallum", "lazard")
REQUIRED = {
    "circle-parabola-sentence", "sqrt-exists", "inverse-exists", "lower-bound",
    "bounded-above", "disc", "circle-parabola", "quadratic-nonneg", "invertible",
    "negative-root", "kahan-centre", "product-value", "discriminant-witness",
    "quadratic-root", "davenport-heintz", "iff-sign-rule", "iff-root-sign",
}
# The operator expected to produce each answer when it differs from the requested one.
# McCallum's operator needs every projection factor to be nullified over no cell
# (well-orientedness); otherwise `qe` falls back to Collins'. In product-value,
# `x y - a` vanishes identically over `a = x = 0`. In quadratic-root, the projection
# factor `b^2 - 4 a c`, read as a polynomial in `c`, vanishes identically over
# `a = b = 0`, below the quadratic `a x^2 + b x + c` itself, which vanishes over
# `a = b = c = 0`. Lazard's operator lifts over nullified factors by Lazard
# evaluation, and Collins' needs no condition. A refused projection basis or an
# answer that is not projection-definable would also fall back; any fallback not
# recorded here fails the check below.
FALLBACK = {
    ("product-value", "mccallum"): "collins",
    ("quadratic-root", "mccallum"): "collins",
}


def require(condition, message):
    if not condition:
        raise OracleMismatch(message)


def reference(z3, case, x):
    """Hand-derived quantifier-free answer of each committed case."""
    t, f = z3.BoolVal(True), z3.BoolVal(False)
    refs = {
        "circle-parabola-sentence": lambda: t,
        "sqrt-exists": lambda: t,
        "inverse-exists": lambda: f,
        "lower-bound": lambda: t,
        "bounded-above": lambda: f,
        # The sign of a product: x > 0 ↔ (y > 0 ↔ x y > 0) whenever x, y ≠ 0.
        "iff-sign-rule": lambda: t,
        # y = ±√x needs x ≥ 0; at x = 0 both sides of the biconditional are false.
        "iff-root-sign": lambda: x[0] >= 0,
        "disc": lambda: z3.And(x[0] > -1, x[0] < 1),
        # Substitute y = x^2 into the circle.
        "circle-parabola": lambda: x[0] ** 4 + x[0] ** 2 - 1 == 0,
        # The discriminant b^2 - 4 is nonpositive.
        "quadratic-nonneg": lambda: x[0] * x[0] <= 4,
        "invertible": lambda: x[0] != 0,
        "negative-root": lambda: x[0] > 0,
        # The ellipse points farthest from the origin are (c ± 1/4, 0).
        "kahan-centre": lambda: z3.And(4 * x[0] <= 3, 4 * x[0] >= -3),
        # x = 0 forces a = 0; then y = 0 works for x = 0 and y = a / x otherwise.
        "product-value": lambda: x[0] == 0,
        # For fixed x the quadratic in y is nonnegative iff x^2 <= 4a.
        "discriminant-witness": lambda: x[0] >= 0,
        "quadratic-root": lambda: z3.Or(
            z3.And(x[0] != 0, x[1] * x[1] - 4 * x[0] * x[2] >= 0),
            z3.And(x[0] == 0, x[1] != 0),
            z3.And(x[0] == 0, x[1] == 0, x[2] == 0)),
        # Davenport and Heintz (1988): the formula defines {1, -1}.
        "davenport-heintz": lambda: z3.Or(x[0] == 1, x[0] == -1),
    }
    require(case in refs, f"no reference answer for {case}")
    return refs[case]()


def poly(z3, terms, xs):
    require(isinstance(terms, list), "malformed terms")
    total = z3.RealVal(0)
    for mono, coeff in terms:
        require(type(coeff) is int and len(mono) == len(xs), "malformed term")
        t = z3.RealVal(coeff)
        for x, e in zip(xs, mono):
            require(type(e) is int and e >= 0, "malformed exponent")
            for _ in range(e):
                t = t * x
        total = total + t
    return total


def formula(z3, body, xs):
    op = body["op"]
    if op == "atom":
        p = poly(z3, body["terms"], xs)
        return {"eq": p == 0, "ne": p != 0, "lt": p < 0, "le": p <= 0,
                "gt": p > 0, "ge": p >= 0}[body["cmp"]]
    if op == "true":
        return z3.BoolVal(True)
    if op == "false":
        return z3.BoolVal(False)
    if op == "not":
        return z3.Not(formula(z3, body["arg"], xs))
    if op in ("and", "or", "iff"):
        a, b = formula(z3, body["left"], xs), formula(z3, body["right"], xs)
        if op == "iff":
            return a == b
        return z3.And(a, b) if op == "and" else z3.Or(a, b)
    raise OracleMismatch(f"unknown connective {op}")


def check_record(z3, record):
    require(record.get("schema") == "hex-cad" and record.get("version") == 1,
            "foreign schema")
    n, qs = record["free"], record["prefix"]
    require(type(n) is int and n >= 0 and isinstance(qs, list) and
            all(q in ("exists", "forall") for q in qs), "malformed prefix")
    require(record["status"] == "ok", f"Lean failed: {record['status']}")
    xs = [z3.Real(f"x{i}") for i in range(n + len(qs))]
    phi = formula(z3, record["matrix"], xs)
    for i in reversed(range(len(qs))):
        x = xs[n + i]
        phi = z3.Exists([x], phi) if qs[i] == "exists" else z3.ForAll([x], phi)
    psi = formula(z3, record["answer"], xs[:n])
    qf = z3.SolverFor("QF_NRA")
    qf.set("timeout", 20000)
    qf.add(z3.Xor(psi, reference(z3, record["case"], xs[:n])))
    agree = str(qf.check())
    require(agree == "unsat", f"answer against reference answer: Z3 {agree}")
    s = z3.Solver()
    s.set("timeout", 5000)
    s.add(z3.Xor(phi, psi))
    result = str(s.check())
    require(result != "sat", "Z3 found a point where the answer differs from the formula")
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--profile", default="ci")
    parser.add_argument("--seed", type=int, default=0)
    parser.add_argument("--failure-dir", type=Path, default=ROOT / "conformance-failures")
    args = parser.parse_args()
    try:
        import z3
    except ImportError:
        if os.environ.get("HEX_REQUIRE_ORACLES") == "1":
            print("FAIL HexCAD: z3 is required", file=sys.stderr)
            return 1
        print("SKIP HexCAD: z3-solver unavailable")
        return 0
    if not (version("z3-solver") == "4.15.4.0" and z3.get_version() == (4, 15, 4, 0)):
        print(f"FAIL HexCAD: requires {VERSION}", file=sys.stderr)
        return 1
    source = args.source or (DEFAULT if args.check else None)
    stream = Path(source).open() if source else sys.stdin
    seen, failures, counts = set(), 0, {}
    try:
        for line in stream:
            record = json.loads(line)
            case = record.get("case")
            key = (case, record.get("requested", "collins"))
            try:
                require(isinstance(case, str) and key not in seen, "duplicate or missing case")
                require(key[1] in OPERATORS, "malformed operator")
                expected = FALLBACK.get(key, key[1])
                require(record.get("operator") == expected,
                        f"operator {record.get('operator')} under {key[1]}, expected {expected}")
                seen.add(key)
                result = check_record(z3, record)
                counts[result] = counts.get(result, 0) + 1
            except (OracleMismatch, KeyError, TypeError, ValueError, ArithmeticError) as exc:
                failures += 1
                write_failure(args.failure_dir, library="HexCAD", profile=args.profile,
                              seed=args.seed, case_id=f"{case}/{key[1]}", kind="qe",
                              input_record=record, lean_output=record.get("answer"),
                              oracle_output=None, oracle_name="Z3 nlsat",
                              oracle_version=VERSION, diff=str(exc))
                print(f"FAIL {case}: {exc}", file=sys.stderr)
        missing = {(c, op) for c in REQUIRED for op in OPERATORS} - seen
        if missing:
            failures += 1
            print(f"FAIL missing cases: {sorted(missing)}", file=sys.stderr)
    finally:
        if source:
            stream.close()
    summary = ", ".join(f"{k}={v}" for k, v in sorted(counts.items()))
    print(f"HexCAD: {len(seen)} records, {failures} failures ({VERSION}; quantified check {summary})")
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
