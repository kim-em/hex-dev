#!/usr/bin/env python3
"""Check HexVirtualSubst eliminations and decisions with pinned Z3.

Pin: z3-solver 4.15.4.0 and numeric runtime version (4, 15, 4, 0).

An `elim` record holds an input `phi` of arity n+1, the quantifier on its last
coordinate `x`, and Lean's quantifier-free output `psi` of arity n. For `exists`
the oracle checks `psi <-> exists x, phi` as two unsatisfiable queries:
`phi and not psi` (quantifier-free, `qfnra`) and `psi and forall x, not phi`
(quantified: Z3's default solver, then `nlqsat`); dually for `forall`. Each
solver has a 2 s limit per query; a Z3 `unknown` is reported, not a
disagreement. A declined record must name the
expected reason; only `cubic-declined` is expected to decline.

A `decide` record holds a closed prefix and matrix with Lean's verdict
(`true` or `false`; every decision fixture is expected to decide). Z3 decides the sentence, or
failing that its negation, in the same way; a definite Lean verdict must match a
definite Z3 verdict.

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
LIBRARY = "HexVirtualSubst"
DEFAULT = ROOT / "conformance-fixtures/HexVirtualSubst/elim.jsonl"
REQUIRED = {
    "quadratic-root", "half-bound", "reciprocal", "positive-quadratic", "cubic-declined",
    "am-gm", "am-gm-strict", "half-bound-sentence", "no-maximum", "unit-root",
}
DECLINED = {"cubic-declined": "Hex.VirtualSubst.Reason.degreeExceeded 1 3 2"}
TIMEOUT_MS = 2000


def require(condition, message):
    if not condition:
        raise OracleMismatch(message)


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
    if op in ("and", "or"):
        a, b = formula(z3, body["left"], xs), formula(z3, body["right"], xs)
        return z3.And(a, b) if op == "and" else z3.Or(a, b)
    raise OracleMismatch(f"unknown connective {op}")


def solve(z3, constraint, quantified):
    """Z3's verdict; a quantified query tries the default solver, then `nlqsat`."""
    solvers = [z3.Solver, lambda: z3.Tactic("nlqsat").solver()] if quantified else \
        [lambda: z3.SolverFor("QF_NRA")]
    for make in solvers:
        s = make()
        s.set("timeout", TIMEOUT_MS)
        s.add(constraint)
        verdict = str(s.check())
        if verdict != "unknown":
            return verdict
    return "unknown"


def check_elim(z3, record):
    n1 = record["arity"]
    require(type(n1) is int and n1 >= 1, "malformed arity")
    xs = [z3.Real(f"x{i}") for i in range(n1)]
    phi = formula(z3, record["input"], xs)
    case = record["case"]
    if record["output"] is None:
        require(case in DECLINED and DECLINED[case] == record["reason"],
                f"unexpected decline {record['reason']}")
        return "declined"
    require(case not in DECLINED, "expected a decline")
    psi = formula(z3, record["output"], xs[:-1])
    x = xs[-1]
    if record["quantifier"] == "exists":
        sound, complete = z3.And(phi, z3.Not(psi)), z3.And(psi, z3.ForAll([x], z3.Not(phi)))
    else:
        require(record["quantifier"] == "forall", "malformed quantifier")
        sound, complete = z3.And(z3.Not(phi), psi), z3.And(z3.Not(psi), z3.ForAll([x], phi))
    verdicts = (solve(z3, sound, False), solve(z3, complete, True))
    require("sat" not in verdicts, f"output is not equivalent (Z3 {verdicts})")
    return "equivalent" if verdicts == ("unsat", "unsat") else "unknown"


def check_decide(z3, record):
    qs = record["prefix"]
    require(isinstance(qs, list) and all(q in ("exists", "forall") for q in qs),
            "malformed prefix")
    xs = [z3.Real(f"x{i}") for i in range(len(qs))]
    sentence = formula(z3, record["matrix"], xs)
    for x, q in reversed(list(zip(xs, qs))):
        sentence = z3.Exists([x], sentence) if q == "exists" else z3.ForAll([x], sentence)
    expected = solve(z3, sentence, True)
    if expected == "unknown" and solve(z3, z3.Not(sentence), True) == "sat":
        expected = "unsat"
    verdict = record["verdict"]
    require(verdict in (True, False), f"no closed verdict ({verdict})")
    if expected != "unknown":
        require(verdict == (expected == "sat"), f"Lean {verdict}, Z3 {expected}")
    return f"{verdict}/{expected}"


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
            print(f"FAIL {LIBRARY}: z3 is required", file=sys.stderr)
            return 1
        print(f"SKIP {LIBRARY}: z3-solver unavailable")
        return 0
    if not (version("z3-solver") == "4.15.4.0" and z3.get_version() == (4, 15, 4, 0)):
        print(f"FAIL {LIBRARY}: requires {VERSION}", file=sys.stderr)
        return 1
    source = args.source or (DEFAULT if args.check else None)
    stream = Path(source).open() if source else sys.stdin
    seen, failures, counts = set(), 0, {}
    try:
        for line in stream:
            record = json.loads(line)
            case = record.get("case")
            try:
                require(record.get("schema") == "hex-virtual-subst" and
                        record.get("version") == 1, "foreign schema")
                require(isinstance(case, str) and case not in seen, "duplicate or missing case")
                seen.add(case)
                kind = record["kind"]
                if kind == "elim":
                    result = check_elim(z3, record)
                else:
                    require(kind == "decide", "unknown kind")
                    result = check_decide(z3, record)
                counts[result] = counts.get(result, 0) + 1
            except (OracleMismatch, KeyError, TypeError, ValueError, ArithmeticError) as exc:
                failures += 1
                write_failure(args.failure_dir, library=LIBRARY, profile=args.profile,
                              seed=args.seed, case_id=str(case), kind=str(record.get("kind")),
                              input_record=record, lean_output=record.get("output"),
                              oracle_output=None, oracle_name="Z3",
                              oracle_version=VERSION, diff=str(exc))
                print(f"FAIL {case}: {exc}", file=sys.stderr)
        missing = REQUIRED - seen
        if missing:
            failures += 1
            print(f"FAIL missing cases: {sorted(missing)}", file=sys.stderr)
    finally:
        if source:
            stream.close()
    summary = ", ".join(f"{k}={c}" for k, c in sorted(counts.items()))
    print(f"{LIBRARY}: {len(seen)} cases, {failures} failures ({VERSION}; {summary})")
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
