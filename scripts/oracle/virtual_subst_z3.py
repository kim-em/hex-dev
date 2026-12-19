#!/usr/bin/env python3
"""Check HexVirtualSubst eliminations and decisions with pinned Z3.

Pin: z3-solver 4.15.4.0 and numeric runtime version (4, 15, 4, 0).

An `elim` record holds an input `phi` of arity n+1, the quantifier on its last
coordinate `x`, and Lean's quantifier-free output `psi` of arity n. For `exists`
the oracle checks `psi <-> exists x, phi` as two unsatisfiable queries:
`phi and not psi` (quantifier-free, `qfnra`) and `psi and forall x, not phi`
(quantified: Z3's default solver, then `nlqsat`); dually for `forall`. Each
solver runs under a deterministic resource limit (`RLIMIT`), with a wall-clock
guard (`WALL_MS`) against a stalled search. A record whose outcome Z3 leaves
unsettled fails the run. The `ci` fixture holds only records Z3 settles: of the
seeded eliminations Z3 does not decide, those Redlog decides are in the `local`
fixture, which Redlog checks, and the rest are emitted in no fixture (#12201). A certificate shown
inequivalent by one query is settled whatever the other query returns. Only
`cubic-declined` is expected to decline, and the oracle derives its reason from
the input (`decline_reason`): `degreeExceeded` at the degree in the eliminated
coordinate of the first atom above degree two, with no Gauss pivot tried.

A `decide` record holds a closed prefix and matrix with Lean's verdict
(`true` or `false`; every decision fixture is expected to decide). Z3 decides the sentence, or
failing that its negation, in the same way; a definite Lean verdict must match a
definite Z3 verdict.

A `certificate` record holds an input of arity n+1, its quantifier, a proposed
output with a rewrite trace, Lean's `Kernel.checkElim` verdict and the intended
one, and the claimed truth of the proposal (`equivalent` or `inequivalent`). The
verdict must be the intended one, and Z3 checks the claimed truth with the two
`elim` queries, independently of the checker: an equivalent proposal must make
both unsatisfiable, an inequivalent one must make one satisfiable. A
`refutation` record holds a formula, a refutation certificate, the verdict of
`Kernel.checkRefute` (mode `exists`: no point satisfies the formula) or
`Kernel.proveForall` (mode `forall`: every point does), the intended verdict,
and the claim's truth (`unsat` or `sat` for the formula, or for its negation in
mode `forall`), which Z3 checks. Lean must not accept an inequivalent proposal or
a refutation of a satisfiable claim, whatever the labels. For an accepted
refutation each weakening step in `steps` is checked as well: an elimination of
`D` to `W` must make `(exists x, D) and not W` unsatisfiable, and a leaf whose
rule reads the conjuncts `W` of its context `D` must make `D and not W` and `W`
unsatisfiable.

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
    "cert-quadratic-produced", "cert-omitted-linear-branch", "cert-missing-guard",
    "cert-reversed-inequality", "cert-strengthened-disjunct", "cert-stale-input",
    "cert-guarded-forged", "refute-am-gm", "refute-elim-produced", "refute-branch-unfinished",
}
DECLINED = {"cubic-declined"}
# Z3 resource units per solver call, each in a fresh context. The largest query
# a decided record needs takes 9.0M (random-4, 2.8 s); the wall-clock guard only
# stops a search that the resource count does not bound.
RLIMIT = 50_000_000
WALL_MS = 60_000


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
    if op == "iff":
        return formula(z3, body["left"], xs) == formula(z3, body["right"], xs)
    raise OracleMismatch(f"unknown connective {op}")


def solve(z3, constraint, quantified):
    """Z3's verdict; a quantified query tries the default solver, then `nlqsat`.
    Each solver call gets a fresh context, so its verdict and resource use do not
    depend on the queries before it."""
    solvers = [lambda c: z3.Solver(ctx=c), lambda c: z3.Tactic("nlqsat", ctx=c).solver()] \
        if quantified else [lambda c: z3.SolverFor("QF_NRA", ctx=c)]
    for make in solvers:
        ctx = z3.Context()
        s = make(ctx)
        s.set("rlimit", RLIMIT)
        s.set("timeout", WALL_MS)
        s.add(constraint.translate(ctx))
        verdict = str(s.check())
        if verdict != "unknown":
            return verdict
    return "unknown"


def atoms(body):
    """The atoms of a formula body, left to right."""
    op = body["op"]
    if op == "atom":
        return [body]
    if op in ("true", "false"):
        return []
    if op == "not":
        return atoms(body["arg"])
    return atoms(body["left"]) + atoms(body["right"])


def normalized(terms):
    """The terms with like monomials summed and zero coefficients dropped."""
    out = {}
    for mono, coeff in terms:
        out[tuple(mono)] = out.get(tuple(mono), 0) + coeff
    return {m: c for m, c in out.items() if c != 0}


def equations(body, negated=False):
    """The polynomials `p` with `p = 0` a top-level conjunct of the body, or of its
    negation when `negated`: the equations a Gauss pivot may use."""
    op = body["op"]
    if op == "atom":
        return [body["terms"]] if body["cmp"] == ("ne" if negated else "eq") else []
    if op == "not":
        return equations(body["arg"], not negated)
    if op == ("or" if negated else "and"):
        return equations(body["left"], negated) + equations(body["right"], negated)
    return []


def decline_reason(z3, record):
    """The decline the input calls for, derived from the input alone. Lean
    eliminates `exists x` from the input and `forall x` as `not exists x, not
    input`; it declines at the first atom, left to right, whose normalized
    polynomial has degree above two in `x`, the last coordinate, with reason
    `degreeExceeded` when it tried no Gauss pivot. With a positive step budget and
    a top-level equation linear in `x` whose `x` coefficient is a nonzero constant
    it tries that pivot first, and whether the pivot then fits the budgets is not
    derived here, so such a decline is a failure."""
    n1 = record["arity"]
    require(type(n1) is int and n1 >= 1, "malformed arity")
    formula(z3, record["input"], [z3.Real(f"x{i}") for i in range(n1)])
    require(record["quantifier"] in ("exists", "forall"), "malformed quantifier")
    degree = lambda terms: max((m[-1] for m in normalized(terms)), default=0)
    offending = [degree(a["terms"]) for a in atoms(record["input"]) if degree(a["terms"]) > 2]
    require(offending, "declined with every atom of degree at most two")
    d = offending[0]

    def pivot(terms):
        poly = normalized(terms)
        lead = {m: c for m, c in poly.items() if m[-1] == 1}
        return degree(terms) == 1 and list(lead) == [(0,) * (n1 - 1) + (1,)]

    steps = record["budget"]["maxSteps"]
    require(type(steps) is int and steps >= 0, "malformed budget")
    require(steps == 0 or
            not any(pivot(p) for p in equations(record["input"], record["quantifier"] == "forall")),
            "declined although a Gauss pivot applies")
    return f"Hex.VirtualSubst.Reason.degreeExceeded {n1 - 1} {d} 2"


def check_elim(z3, record):
    case = record["case"]
    if record["output"] is None:
        require(case in DECLINED, f"unexpected decline {record['reason']}")
        expected = decline_reason(z3, record)
        require(record["reason"] == expected, f"decline {record['reason']}, expected {expected}")
        return "declined"
    require(case not in DECLINED, "expected a decline")
    sound, complete = elim_queries(z3, record, record["output"])
    verdicts = (solve(z3, sound, False), solve(z3, complete, True))
    require("sat" not in verdicts, f"output is not equivalent (Z3 {verdicts})")
    return "equivalent" if verdicts == ("unsat", "unsat") else "unknown"


def elim_queries(z3, record, output):
    """Lean's `sound` and `complete` queries for `output <-> Q x, input`."""
    n1 = record["arity"]
    require(type(n1) is int and n1 >= 1, "malformed arity")
    xs = [z3.Real(f"x{i}") for i in range(n1)]
    phi = formula(z3, record["input"], xs)
    psi = formula(z3, output, xs[:-1])
    x = xs[-1]
    if record["quantifier"] == "exists":
        return z3.And(phi, z3.Not(psi)), z3.And(psi, z3.ForAll([x], z3.Not(phi)))
    require(record["quantifier"] == "forall", "malformed quantifier")
    return z3.And(z3.Not(phi), psi), z3.And(z3.Not(psi), z3.ForAll([x], phi))


def expect_verdict(record):
    expected = record["expected"]
    require(expected in ("accept", "reject"), "malformed expected verdict")
    require(record["verdict"] == (expected == "accept"),
            f"Lean verdict {record['verdict']}, expected {expected}")


def check_certificate(z3, record):
    expect_verdict(record)
    sound, complete = elim_queries(z3, record, record["proposal"]["output"])
    verdicts = (solve(z3, sound, False), solve(z3, complete, True))
    claim = record["semantics"]
    require("sat" not in verdicts or not record["verdict"], "Lean accepted an inequivalent proposal")
    if claim == "equivalent":
        require("sat" not in verdicts, f"proposal is not equivalent (Z3 {verdicts})")
        return "equivalent" if verdicts == ("unsat", "unsat") else "unknown"
    require(claim == "inequivalent", "malformed semantics")
    if "sat" in verdicts:
        return "inequivalent"
    require("unknown" in verdicts, "proposal claimed inequivalent is equivalent")
    return "unknown"


def check_refutation(z3, record):
    expect_verdict(record)
    n1 = record["arity"]
    require(type(n1) is int and n1 >= 1, "malformed arity")
    xs = [z3.Real(f"x{i}") for i in range(n1)]
    phi = formula(z3, record["input"], xs)
    mode = record["mode"]
    require(mode in ("exists", "forall"), "malformed mode")
    target = phi if mode == "exists" else z3.Not(phi)
    claim = record["semantics"]
    require(claim in ("sat", "unsat"), "malformed semantics")
    verdict = solve(z3, target, False)
    if verdict == "unknown":
        return "unknown"
    require(verdict == claim, f"claimed {claim}, Z3 {verdict}")
    require(claim == "unsat" or not record["verdict"], "accepted refutation of a satisfiable claim")
    if record["verdict"] and not check_steps(z3, record):
        return "unsat/steps-unknown"
    return claim


def check_steps(z3, record):
    """The weakening steps of an accepted refutation: each `elim` output follows from
    the quantified conjunction, and each leaf's premises follow from its context and
    are refuted. Returns whether every query was decided."""
    decided = True
    for k, step in enumerate(record["steps"]):
        m = step["arity"]
        require(type(m) is int and m >= 0, "malformed step arity")
        xs = [z3.Real(f"x{i}") for i in range(m)]
        d = formula(z3, step["context"], xs)
        if step["step"] == "elim":
            require(m >= 1, "elimination at arity zero")
            w = formula(z3, step["output"], xs[:-1])
            queries = [(z3.And(z3.Exists([xs[-1]], d), z3.Not(w)), True)]
        else:
            require(step["step"] == "leaf", "unknown step")
            require(step["accepted"] is True, f"step {k}: leaf rejected in an accepted tree")
            w = formula(z3, step["premises"], xs)
            queries = [(z3.And(d, z3.Not(w)), False), (w, False)]
        for query, quantified in queries:
            verdict = solve(z3, query, quantified)
            require(verdict != "sat", f"step {k} ({step['step']}) fails")
            decided = decided and verdict == "unsat"
    return decided


def check_decide(z3, record):
    qs = record["prefix"]
    require(isinstance(qs, list) and all(q in ("exists", "forall") for q in qs),
            "malformed prefix")
    xs = [z3.Real(f"x{i}") for i in range(len(qs))]
    sentence = formula(z3, record["matrix"], xs)
    for x, q in reversed(list(zip(xs, qs))):
        sentence = z3.Exists([x], sentence) if q == "exists" else z3.ForAll([x], sentence)
    expected = solve(z3, sentence, True)
    if expected == "unknown":
        expected = {"sat": "unsat", "unsat": "sat"}.get(
            solve(z3, z3.Not(sentence), True), "unknown")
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
    seen, failures, counts, undecided = set(), 0, {}, []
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
                elif kind == "certificate":
                    result = check_certificate(z3, record)
                elif kind == "refutation":
                    result = check_refutation(z3, record)
                else:
                    require(kind == "decide", "unknown kind")
                    result = check_decide(z3, record)
                counts[result] = counts.get(result, 0) + 1
                if "unknown" in result:
                    undecided.append(case)
                    require(False, f"Z3 did not decide ({result})")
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
    if undecided:
        print(f"{LIBRARY}: not decided by Z3: {', '.join(undecided)}")
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
