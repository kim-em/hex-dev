#!/usr/bin/env python3
"""Check HexCoverings satisfiability verdicts and models with pinned Z3.

Pin: z3-solver 4.15.4.0 and numeric runtime version (4, 15, 4, 0).

For every record the oracle rebuilds the formula from its normalized integer
terms and decides it with Z3's nonlinear real arithmetic (`qfnra`, nlsat).
A Lean `sat` or `unsat` verdict must agree with a definite Z3 verdict; Lean's
`unknown` and Z3's `unknown` are not disagreements. A `sat` record must also
carry an exact model: each coordinate has exactly one encoding, an exact
rational or the unique root of its integer polynomial, of degree at least two
with a positive leading coefficient, in an open rational interval. Z3 checks
existence and uniqueness of that root, that the root is irrational (the exact
value of Z3's model, which is unique, is not a rational constant), and that
the formula holds at the selected point. (Irreducibility and primitivity of
those polynomials are checked by `coverings_flint.py`.)

The literal sample of the model certificate (`θ` the unique root of `m` in
`(lo, hi)`, coordinates `aᵢ(θ)/dᵢ`) is checked differently, since `θ` may be
rational: Z3 checks that `m` has exactly one root in the interval, that both
endpoints are dyadic, as the SPEC's literal sample requires, and not roots of
`m`, as the replay's Tarski query requires, that the formula holds at the
sample, and that the sample is the canonical model's point; and that `m` has
degree one when the tuple is rational, as the SPEC's rational tuples do. The
model's algebraic coordinates are checked irrational, so the tuple is rational
exactly when every model coordinate is an exact rational. Squarefreeness of
`m` is checked by `coverings_flint.py`. The record of `constant-true` is also
checked with eight corruptions (`literal_mutations`), each of which must be rejected by the check
it targets (its message is matched). An
`unsat` record must report that its refutation certificate passed the Lean
checker, and records its projection operator and the literal certificate's size and hash.
Every atom must be in Lean's canonical term order (nonzero coefficients,
exponents strictly decreasing lexicographically), as the normalized formula
is written; `two-circles-model` with its first atom's terms reversed must
reject. Those fields are metadata; the certificate's content is checked independently by
`coverings_refutation_flint.py` on the `refutations.jsonl` stream.

Mode: `if_available`. A missing `z3` import is a SKIP unless
`HEX_REQUIRE_ORACLES=1`.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from importlib.metadata import version
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.oracle.common import OracleMismatch, write_failure  # noqa: E402

VERSION = "z3-solver 4.15.4.0"
DEFAULT = ROOT / "conformance-fixtures/HexCoverings/search.jsonl"
REQUIRED = {
    "square-negative", "nlsat-example5", "circle-parabola", "two-circles",
    "kahan-specialization", "sphere-section", "tower4", "tower8", "octic", "octic-model",
    "quartic", "quartic-model", "fibre-dodecic", "fibre-dodecic-model", "constant-true",
}
# The record whose certificate `literal_mutations` corrupts.
MUTATED = "constant-true"
# The record whose first atom `order_mutation` writes in another term order.
ORDERED = "two-circles-model"
MUTATIONS = 9


def literal_mutations(line):
    """Corruptions of the `constant-true` literal sample, each with the rejection
    `check_literal` must give (a substring of its message): `m = t (t - 1)`, whose second root
    is the endpoint `1`, and `m = t (t - 2)`, of degree two for the rational tuple `(0, 0)`,
    once with constant coordinates and once with the first written `t/1`. All keep the
    isolated root `0` and the point. The others corrupt the first model coordinate `0`: as
    the root of `t`, or of `t + 0 t²` (degree one, three coefficients), in `(-1, 1)`; as the
    rational root `0` of `t (t - 2)` there; with both a `rat` and a `poly` encoding; and as
    the root `√2` of `2 - t²` in `(1, 2)`, a negated minimal polynomial."""
    out = []
    for what, m, num, expect in (
            ("a root of m at an endpoint", [0, -1, 1], [], "a root of m at an endpoint"),
            ("a rational tuple with m of degree two", [0, -2, 1], [], "not of degree one"),
            ("a rational tuple written t/1 with m of degree two", [0, -2, 1], [0, 1],
             "not of degree one")):
        bad = json.loads(line)
        bad["certificate"]["m"] = m
        bad["certificate"]["coords"][0]["num"] = num
        out.append((what, bad, expect))
    for what, coord, expect in (
            ("a model coordinate as the root of t", {"poly": [0, 1], "lo": [-1, 1], "hi": [1, 1]},
             "degree below two"),
            ("a model coordinate as the root of t + 0 t²",
             {"poly": [0, 1, 0], "lo": [-1, 1], "hi": [1, 1]}, "degree below two"),
            ("a model coordinate as the rational root of t (t - 2)",
             {"poly": [0, -2, 1], "lo": [-1, 1], "hi": [1, 1]}, "rational root"),
            ("a model coordinate with two encodings",
             {"rat": [0, 1], "poly": [-2, 0, 1], "lo": [1, 1], "hi": [2, 1]},
             "exactly one encoding"),
            ("a model coordinate polynomial negated",
             {"poly": [2, 0, -1], "lo": [1, 1], "hi": [2, 1]},
             "positive leading coefficient")):
        bad = json.loads(line)
        bad["model"][0] = coord
        out.append((what, bad, expect))
    return out


def order_mutation(line):
    """The record with its first atom's terms reversed: the same polynomial to a solver, but
    not in the canonical term order of the normalized formula."""
    bad = json.loads(line)
    body = bad["body"]
    while body["op"] != "atom":
        body = body["arg"] if body["op"] == "not" else body["left"]
    body["terms"].reverse()
    return ("an atom in another term order", bad, "canonical term order")


def mutations_for(case, line):
    """The corruptions of a record that the runners must see rejected, by case."""
    if case == MUTATED:
        return literal_mutations(line)
    if case == ORDERED:
        return [order_mutation(line)]
    return []


def canonical_terms(terms, what):
    """A term list in Lean's canonical kernel form (`MvPoly.Kernel.isCanonical`): nonzero
    coefficients and exponent tuples strictly decreasing lexicographically, the first variable
    most significant, as the normalized formula of a record is written."""
    require(isinstance(terms, list) and all(
        isinstance(t, list) and len(t) == 2 and type(t[1]) is int and isinstance(t[0], list) and
        all(type(e) is int and e >= 0 for e in t[0]) for t in terms), f"malformed {what}")
    require(all(t[1] != 0 for t in terms), f"a zero coefficient in {what}")
    require(all(a[0] > b[0] for a, b in zip(terms, terms[1:])),
            f"{what} is not in canonical term order")
    return terms


def require(condition, message):
    if not condition:
        raise OracleMismatch(message)


def rat(value):
    require(isinstance(value, list) and len(value) == 2 and
            all(type(v) is int for v in value) and value[1] > 0, "malformed rational")
    return Fraction(value[0], value[1])


def horner(z3, coeffs, v):
    """Horner form, avoiding `v ** 0`, which Z3 leaves unspecified at zero."""
    total = z3.RealVal(0)
    for c in reversed(coeffs):
        total = total * v + z3.RealVal(c)
    return total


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
        p = poly(z3, canonical_terms(body["terms"], "a formula atom"), xs)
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


def solve(z3, constraints):
    s = z3.SolverFor("QF_NRA")
    s.set("timeout", 20000)
    s.add(*constraints)
    return str(s.check())


def rational_root(z3, constraints, x):
    """Whether `x` is rational in a model of `constraints`, which determine it: the exact model
    value is a rational constant rather than an algebraic number. The cvc5 adapter supplies its
    own."""
    if hasattr(z3, "rational_root"):
        return z3.rational_root(constraints, x)
    s = z3.SolverFor("QF_NRA")
    s.set("timeout", 20000)
    s.add(*constraints)
    require(str(s.check()) == "sat", "an isolating interval contains no root")
    return z3.is_rational_value(s.model().eval(x, model_completion=True))


def coordinate(z3, x, coord):
    require(isinstance(coord, dict) and set(coord) in ({"rat"}, {"poly", "lo", "hi"}),
            "a model coordinate without exactly one encoding")
    if "rat" in coord:
        q = rat(coord["rat"])
        return [x == z3.RealVal(f"{q.numerator}/{q.denominator}")], None
    coeffs = coord["poly"]
    require(isinstance(coeffs, list) and all(type(c) is int for c in coeffs),
            "malformed minimal polynomial")
    require(len(coeffs) >= 3 and coeffs[-1] != 0,
            "a model coordinate polynomial of degree below two")
    require(coeffs[-1] > 0, "a model coordinate polynomial without a positive leading coefficient")
    lo, hi = rat(coord["lo"]), rat(coord["hi"])
    require(lo < hi, "empty isolating interval")

    def value(v):
        return horner(z3, coeffs, v)

    def inside(v):
        return z3.And(v > z3.RealVal(f"{lo.numerator}/{lo.denominator}"),
                      v < z3.RealVal(f"{hi.numerator}/{hi.denominator}"))

    other = z3.Real(f"{x}_other")
    unique = [value(x) == 0, inside(x), value(other) == 0, inside(other), other != x]
    return [value(x) == 0, inside(x)], unique


def check_literal(z3, cert, xs, phi, canonical, rational):
    """The certificate sample: the unique root θ of m in (lo, hi) and
    coordinates aᵢ(θ)/dᵢ must satisfy the formula and denote the canonical
    search model (`canonical` pins each coordinate to a unique value)."""
    require(isinstance(cert, dict), "missing model certificate")
    m = cert["m"]
    require(isinstance(m, list) and len(m) >= 2 and all(type(c) is int for c in m),
            "malformed defining polynomial")
    lo, hi = rat(cert["lo"]), rat(cert["hi"])
    require(all(e.denominator & (e.denominator - 1) == 0 for e in (lo, hi)),
            "a certificate interval with an endpoint that is not dyadic")
    require(all(sum(c * e ** i for i, c in enumerate(m)) != 0 for e in (lo, hi)),
            "a root of m at an endpoint of the certificate interval")
    theta, other = z3.Real("theta"), z3.Real("theta_other")

    def ev(coeffs, v):
        return horner(z3, coeffs, v)

    def inside(v):
        return z3.And(v > z3.RealVal(f"{lo.numerator}/{lo.denominator}"),
                      v < z3.RealVal(f"{hi.numerator}/{hi.denominator}"))

    root = [ev(m, theta) == 0, inside(theta)]
    require(solve(z3, root) == "sat", "certificate interval contains no root")
    require(solve(z3, root + [ev(m, other) == 0, inside(other), other != theta]) == "unsat",
            "certificate interval is not isolating")
    coords = cert["coords"]
    require(isinstance(coords, list) and len(coords) == len(xs), "certificate arity")
    require(not rational or len(m) == 2,
            "a rational tuple whose defining polynomial is not of degree one")
    point = list(root)
    for x, c in zip(xs, coords):
        require(type(c["den"]) is int and c["den"] > 0 and
                all(type(a) is int for a in c["num"]), "malformed coordinate")
        point.append(x * c["den"] == ev(c["num"], theta))
    require(solve(z3, point + [z3.Not(phi)]) == "unsat", "certificate sample falsifies the formula")
    require(solve(z3, point + canonical) == "sat", "certificate sample is not the search model")


def check_record(z3, record):
    require(record.get("schema") == "hex-coverings" and record.get("version") == 1,
            "foreign schema")
    n = record["arity"]
    require(type(n) is int and n >= 0 and record["order"] == [f"x{i}" for i in range(n)],
            "malformed variable order")
    xs = [z3.Real(f"x{i}") for i in range(n)]
    phi = formula(z3, record["body"], xs)
    verdict = record["verdict"]
    require(verdict in ("sat", "unsat", "unknown"), "malformed verdict")
    expected = solve(z3, [phi])
    if verdict != "unknown" and expected != "unknown":
        require(verdict == expected, f"Lean {verdict}, oracle {expected}")
    if verdict == "sat":
        model = record["model"]
        require(isinstance(model, list) and len(model) == n, "missing model")
        require(record.get("modelChecked") is True, "Lean did not check its model")
        point = []
        for x, coord in zip(xs, model):
            fixed, unique = coordinate(z3, x, coord)
            if unique is not None:
                require(solve(z3, unique) == "unsat", f"interval for {x} is not isolating")
                require(not rational_root(z3, fixed, x),
                        f"{x} is a rational root in the algebraic encoding")
            point += fixed
        require(solve(z3, point) == "sat", "an isolating interval contains no root")
        require(solve(z3, point + [z3.Not(phi)]) == "unsat", "model falsifies the formula")
        check_literal(z3, record["certificate"], xs, phi, point,
                      all("rat" in coord for coord in model))
    else:
        require(record["model"] is None, "model on a non-sat verdict")
    if verdict == "unsat":
        require(record.get("refutationChecked") is True, "Lean did not check its refutation")
        size = record.get("refutationBytes")
        require(type(size) is int and size > 0, "missing literal refutation size")
        require(isinstance(record.get("refutationHash"), str), "missing literal refutation hash")
        require(record.get("refutationOperator") in ("collins", "mcCallum"),
                "missing refutation operator")
    else:
        require(record.get("refutationBytes") is None, "refutation on a non-unsat verdict")
        require(record.get("refutationOperator") is None, "operator on a non-unsat verdict")
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--profile", default="ci")
    parser.add_argument("--seed", type=int, default=20261211)
    parser.add_argument("--failure-dir", type=Path, default=ROOT / "conformance-failures")
    args = parser.parse_args()
    try:
        import z3
    except ImportError:
        if os.environ.get("HEX_REQUIRE_ORACLES") == "1":
            print("FAIL HexCoverings: z3 is required", file=sys.stderr)
            return 1
        print("SKIP HexCoverings: z3-solver unavailable")
        return 0
    if not (version("z3-solver") == "4.15.4.0" and z3.get_version() == (4, 15, 4, 0)):
        print(f"FAIL HexCoverings: requires {VERSION}", file=sys.stderr)
        return 1
    source = args.source or (DEFAULT if args.check else None)
    stream = Path(source).open() if source else sys.stdin
    seen, failures, counts, mutated = set(), 0, {}, 0
    try:
        for line in stream:
            record = json.loads(line)
            case = record.get("case")
            try:
                require(isinstance(case, str) and case not in seen, "duplicate or missing case")
                seen.add(case)
                for what, bad, expect in mutations_for(case, line):
                    try:
                        check_record(z3, bad)
                    except OracleMismatch as exc:
                        require(expect in str(exc),
                                f"{what} is rejected for another reason: {exc}")
                        mutated += 1
                    else:
                        raise OracleMismatch(f"the oracle accepts {what}")
                expected = check_record(z3, record)
                key = (record["verdict"], expected)
                counts[key] = counts.get(key, 0) + 1
            except (OracleMismatch, KeyError, TypeError, ValueError, ArithmeticError) as exc:
                failures += 1
                write_failure(args.failure_dir, library="HexCoverings", profile=args.profile,
                              seed=args.seed, case_id=str(case), kind="search",
                              input_record=record, lean_output=record.get("verdict"),
                              oracle_output=None, oracle_name="Z3 nlsat",
                              oracle_version=VERSION, diff=str(exc))
                print(f"FAIL {case}: {exc}", file=sys.stderr)
        missing = REQUIRED - seen
        if missing:
            failures += 1
            print(f"FAIL missing cases: {sorted(missing)}", file=sys.stderr)
        if mutated != MUTATIONS:
            failures += 1
            print(f"FAIL {mutated} of {MUTATIONS} sample mutations rejected", file=sys.stderr)
    finally:
        if source:
            stream.close()
    summary = ", ".join(f"{lean}/{z}={c}" for (lean, z), c in sorted(counts.items()))
    print(f"HexCoverings: {len(seen)} cases, {failures} failures ({VERSION}; Lean/Z3 {summary})")
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
