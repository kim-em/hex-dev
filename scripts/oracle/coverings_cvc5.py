#!/usr/bin/env python3
"""Check HexCoverings satisfiability verdicts and models with pinned cvc5.

Pin: cvc5 1.5.0 (the PyPI wheel; nonlinear real arithmetic by cylindrical
algebraic coverings, a different procedure from Z3's nlsat).

The checks are those of `coverings_z3.py`, run with cvc5 as the decision
procedure through a small adapter exposing the part of the `z3` API those
checks use. For every record the oracle rebuilds the formula from its
normalized integer terms and decides it in `QF_NRA`. A Lean `sat` or `unsat`
verdict must agree with a definite cvc5 verdict; Lean's `unknown` and cvc5's
`unknown` are not disagreements. A `sat` record must carry an exact model,
decoded as `coverings_z3.py` documents: cvc5 checks that each algebraic
coordinate's interval holds exactly one root, which is irrational by cvc5's
exact model value, and that the formula holds at the selected point. For the
literal sample of the model certificate it checks that `m` has exactly one
root in the interval, the endpoints are dyadic and not roots of `m`, the
formula holds at the sample, the sample is the canonical model's point, and
`m` has degree one for a rational tuple, with the same eight corruptions of
`constant-true` each rejected by the check it targets. An `unsat` record must report that its refutation
certificate passed the Lean checker; its content is checked by
`coverings_refutation_flint.py`.

Mode: `if_available`, also under `HEX_REQUIRE_ORACLES=1`: a missing `cvc5`
import is a SKIP. The required verdict oracle is `coverings_z3.py`, whose Z3
import the `run_oracles.sh` preflight requires; CI installs the pinned cvc5
wheel, so both run there.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from importlib.metadata import version
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.oracle.common import OracleMismatch, write_failure  # noqa: E402
from scripts.oracle import coverings_z3  # noqa: E402

VERSION = "cvc5 1.5.0"
DEFAULT = coverings_z3.DEFAULT
REQUIRED = coverings_z3.REQUIRED
TIMEOUT_MS = 20000


class Term:
    """A cvc5 term with the arithmetic and comparison operators of a `z3` term."""

    def __init__(self, api, term):
        self.api, self.term = api, term

    def _op(self, kind, other):
        return Term(self.api, self.api.tm.mkTerm(kind, self.term, self.api.lift(other)))

    def __add__(self, other):
        return self._op(self.api.Kind.ADD, other)

    def __mul__(self, other):
        return self._op(self.api.Kind.MULT, other)

    def __eq__(self, other):
        return self._op(self.api.Kind.EQUAL, other)

    def __ne__(self, other):
        return self._op(self.api.Kind.DISTINCT, other)

    def __lt__(self, other):
        return self._op(self.api.Kind.LT, other)

    def __le__(self, other):
        return self._op(self.api.Kind.LEQ, other)

    def __gt__(self, other):
        return self._op(self.api.Kind.GT, other)

    def __ge__(self, other):
        return self._op(self.api.Kind.GEQ, other)

    def __str__(self):
        return str(self.term)

    __hash__ = None


class Solver:
    def __init__(self, api):
        self.api = api
        self.solver = api.cvc5.Solver(api.tm)
        self.solver.setLogic("QF_NRA")
        self.solver.setOption("tlimit-per", str(TIMEOUT_MS))

    def set(self, *_):
        """The timeout is fixed at construction."""

    def add(self, *constraints):
        for c in constraints:
            self.solver.assertFormula(self.api.lift(c))

    def check(self):
        r = self.solver.checkSat()
        return "sat" if r.isSat() else "unsat" if r.isUnsat() else "unknown"


class Api:
    """The subset of the `z3` module that `coverings_z3`'s checks call."""

    def __init__(self, cvc5):
        self.cvc5, self.Kind = cvc5, cvc5.Kind
        self.tm = cvc5.TermManager()
        self.real = self.tm.getRealSort()
        self.names = {}

    def lift(self, value):
        if isinstance(value, Term):
            return value.term
        if isinstance(value, bool):
            return self.tm.mkBoolean(value)
        if isinstance(value, (int, Fraction)):
            return self.tm.mkReal(str(Fraction(value)))
        raise TypeError(f"cannot lift {value!r}")

    def RealVal(self, value):
        return Term(self, self.tm.mkReal(str(Fraction(value))))

    def Real(self, name):
        # One constant per name, so repeated `Real("x0")` calls denote one variable.
        if name not in self.names:
            self.names[name] = self.tm.mkConst(self.real, name)
        return Term(self, self.names[name])

    def BoolVal(self, value):
        return Term(self, self.tm.mkBoolean(value))

    def Not(self, a):
        return Term(self, self.tm.mkTerm(self.Kind.NOT, self.lift(a)))

    def And(self, *args):
        return Term(self, self.tm.mkTerm(self.Kind.AND, *map(self.lift, args)))

    def Or(self, *args):
        return Term(self, self.tm.mkTerm(self.Kind.OR, *map(self.lift, args)))

    def rational_root(self, constraints, x):
        """Whether `x` is rational in a model of `constraints`: cvc5's exact model value is a
        rational constant rather than a real algebraic number."""
        solver = Solver(self)
        solver.solver.setOption("produce-models", "true")
        solver.add(*constraints)
        coverings_z3.require(solver.check() == "sat", "an isolating interval contains no root")
        return solver.solver.getValue(x.term).isRealValue()

    def SolverFor(self, logic):
        assert logic == "QF_NRA"
        return Solver(self)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--profile", default="ci")
    parser.add_argument("--seed", type=int, default=20261211)
    parser.add_argument("--failure-dir", type=Path, default=ROOT / "conformance-failures")
    args = parser.parse_args()
    try:
        import cvc5
    except ImportError:
        print("SKIP HexCoverings: cvc5 unavailable")
        return 0
    if version("cvc5") != "1.5.0":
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
                coverings_z3.require(isinstance(case, str) and case not in seen,
                                     "duplicate or missing case")
                seen.add(case)
                if case == coverings_z3.MUTATED:
                    for what, bad, expect in coverings_z3.literal_mutations(line):
                        try:
                            coverings_z3.check_record(Api(cvc5), bad)
                        except OracleMismatch as exc:
                            coverings_z3.require(
                                expect in str(exc),
                                f"{what} is rejected for another reason: {exc}")
                            mutated += 1
                        else:
                            raise OracleMismatch(f"the oracle accepts {what}")
                expected = coverings_z3.check_record(Api(cvc5), record)
                key = (record["verdict"], expected)
                counts[key] = counts.get(key, 0) + 1
            except (OracleMismatch, KeyError, TypeError, ValueError, ArithmeticError) as exc:
                failures += 1
                write_failure(args.failure_dir, library="HexCoverings", profile=args.profile,
                              seed=args.seed, case_id=f"{case}-cvc5", kind="search",
                              input_record=record, lean_output=record.get("verdict"),
                              oracle_output=None, oracle_name="cvc5",
                              oracle_version=VERSION, diff=str(exc))
                print(f"FAIL {case}: {exc}", file=sys.stderr)
        missing = REQUIRED - seen
        if missing:
            failures += 1
            print(f"FAIL missing cases: {sorted(missing)}", file=sys.stderr)
        if mutated != coverings_z3.MUTATIONS:
            failures += 1
            print(f"FAIL {mutated} of {coverings_z3.MUTATIONS} sample mutations rejected",
                  file=sys.stderr)
    finally:
        if source:
            stream.close()
    summary = ", ".join(f"{lean}/{c5}={c}" for (lean, c5), c in sorted(counts.items()))
    print(f"HexCoverings: {len(seen)} cases, {failures} failures ({VERSION}; Lean/cvc5 {summary})")
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
