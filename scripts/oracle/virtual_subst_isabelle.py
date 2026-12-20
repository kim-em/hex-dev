#!/usr/bin/env python3
"""Cross-check HexVirtualSubst fixtures with the AFP `Virtual_Substitution` export.

Pin: Isabelle2025-2 with AFP 2026-05-29, the procedures `VSGeneral` exported to
SML by `scripts/oracle/vs-isabelle/Hex_VS_Export.thy` and run under the Poly/ML
bundled with that release (`scripts/oracle/setup_virtual_subst_isabelle.sh`).
Inputs use exact integer coefficients; the export's real constants are exact
rationals.

Variables follow the export's de Bruijn convention: under `d` binders, the
coordinate bound by the innermost quantifier is variable 0 and the free
coordinate `i` is variable `i + d`. The checks:

- `elim`: the export eliminates `Q x, input`. When its answer is
  quantifier-free, it and Lean's output are evaluated exactly at fixed rational
  specializations of the parameters and must agree at each. Sampling is a
  cross-check, not an equivalence proof; the Redlog oracle decides the closed
  equivalence.
- `decide`: a closed answer `TrueF`/`FalseF` must match Lean's verdict.
- `certificate`: the export's elimination is compared at the same
  specializations with the proposal; an `equivalent` proposal must agree at
  every one, and an `inequivalent` one that agrees at all of them is reported
  as `undetected`, not as a failure. Lean's verdict must be the intended one,
  and Lean must not accept a proposal that disagrees at a sample.
- `refutation`: the export decides `forall vars, not input` (mode `exists`) or
  `forall vars, input` (mode `forall`); a closed answer must be `TrueF` exactly
  when the claim is `unsat`, and Lean must not accept a refutation of a
  satisfiable claim.

Agreement of open outputs is reported as `agree-sampled`. A well-formed answer
that is still quantified is `unsupported` and listed by case. A driver timeout,
a nonzero exit, a missing answer, an `ERR` answer or a malformed one (including
a variable that is neither free nor bound) is a failure. Mode: `if_available` in CI and `required` for the local campaign: a
missing driver is a SKIP under `--profile ci`, which `scripts/ci/run_oracles.sh`
uses even with `HEX_REQUIRE_ORACLES=1`, and a failure under `--profile local`.
The driver is `HEX_VS_ISABELLE`, reported as unpinned, or else the setup
script's install, whose `VERSION` stamp must name the pinned releases.
"""

from __future__ import annotations

import argparse
import hashlib
from fractions import Fraction
import itertools
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.oracle.common import OracleMismatch, write_failure  # noqa: E402

ISABELLE = "Isabelle2025-2"
AFP = "2026-05-29"
VERSION = f"{ISABELLE}, AFP {AFP} Virtual_Substitution.VSGeneral (SML, Poly/ML)"
LIBRARY = "HexVirtualSubst"
DEFAULT = ROOT / "conformance-fixtures/HexVirtualSubst/elim.jsonl"
TIMEOUT_S = 600
VALUES = [Fraction(v) for v in ("0", "1", "-1", "1/2", "-3/2", "2", "-2", "1/3", "3", "-1/4")]
SAMPLES = 40


def require(condition, message):
    if not condition:
        raise OracleMismatch(message)


def find_driver():
    """The driver and its provenance: `HEX_VS_ISABELLE`, else the pinned install."""
    explicit = os.environ.get("HEX_VS_ISABELLE")
    if explicit:
        explicit = os.path.abspath(explicit)
        ok = os.access(explicit, os.X_OK)
        return (explicit, f"HEX_VS_ISABELLE={explicit} (unpinned)") if ok else (None, None)
    opt = Path(os.environ.get("HEX_TOOLS_OPT", Path.home() / "hex-tools/opt")).resolve()
    default = opt / "vs-isabelle" / "vs_isabelle"
    stamp = default.parent / "VERSION"
    if not (os.access(default, os.X_OK) and stamp.is_file()):
        return None, None
    pins = [line.split()[0] for line in stamp.read_text().splitlines()[:2] if line.split()]
    require(pins == [ISABELLE, f"afp-{AFP}"], f"{stamp} does not record {ISABELLE} and afp-{AFP}")
    for part in ("driver.ML", "vs.ML"):
        require((default.parent / part).is_file(), f"incomplete install: no {part} in {default.parent}")
    ml = hashlib.sha256((default.parent / "driver.ML").read_bytes()).hexdigest()[:12]
    return str(default), f"{VERSION}, driver.ML {ml}"


# --- Encoding Lean fixtures for the driver --------------------------------

def index(i, m, d):
    """De Bruijn variable of coordinate `i` of `m`, the last `d` of them bound."""
    return m - 1 - i if i >= m - d else i + d


def poly_tokens(terms, m, d, negate=False):
    require(isinstance(terms, list), "malformed terms")
    out = [str(len(terms))]
    for mono, coeff in terms:
        require(type(coeff) is int and len(mono) == m, "malformed term")
        factors = [(index(i, m, d), e) for i, e in enumerate(mono) if e]
        out += [str(-coeff if negate else coeff), str(len(factors))]
        for v, e in factors:
            out += [str(v), str(e)]
    return out


def fm_tokens(body, m, d):
    op = body["op"]
    if op == "atom":
        cmp, terms = body["cmp"], body["terms"]
        tag, negate = {"lt": ("L", False), "le": ("K", False), "eq": ("Q", False),
                       "ne": ("Z", False), "gt": ("L", True), "ge": ("K", True)}[cmp]
        return [tag] + poly_tokens(terms, m, d, negate)
    if op == "true":
        return ["T"]
    if op == "false":
        return ["F"]
    if op == "not":
        return ["N"] + fm_tokens(body["arg"], m, d)
    if op in ("and", "or"):
        return (["&" if op == "and" else "|"] + fm_tokens(body["left"], m, d) +
                fm_tokens(body["right"], m, d))
    if op == "iff":
        a, b = fm_tokens(body["left"], m, d), fm_tokens(body["right"], m, d)
        return ["&", "|", "N"] + a + b + ["|", "N"] + b + a
    raise OracleMismatch(f"unknown connective {op}")


def quantified(qs, body, m):
    """`qs` (outermost first) binding the last `len(qs)` of `m` coordinates."""
    toks = fm_tokens(body, m, len(qs))
    for q in reversed(qs):
        toks = ["E" if q == "exists" else "U"] + toks
    return toks


# --- Reading and evaluating the driver's answers --------------------------

def parse_answer(line, free):
    """`(quantifier_free, formula)` for a well-formed driver answer over `free`
    free variables. A residual quantifier is an outcome (`quantifier_free`
    false); an `ERR` answer, an unknown token, a malformed polynomial, a
    variable that is neither free nor bound by an enclosing binder, or trailing
    text is a mismatch."""
    toks = line.split()
    require(toks, "empty driver answer")
    require(toks[0] != "ERR", f"driver error: {' '.join(toks[1:])}")
    require(toks[0] in ("QF", "Q"), f"bad driver answer {toks[0]}")
    pos = 1
    quantifiers = 0

    def take():
        nonlocal pos
        pos += 1
        return toks[pos - 1]

    def nat(t):
        require(t.isdigit(), f"expected a natural number, got {t}")
        return int(t)

    def poly(depth):
        terms = []
        for _ in range(nat(take())):
            a, sep, b = take().partition("/")
            require(sep == "/" and nat(b) > 0, "malformed rational coefficient")
            factors = [(nat(take()), nat(take())) for _ in range(nat(take()))]
            require(all(v < free + depth for v, _ in factors),
                    "answer names a variable that is neither free nor bound")
            terms.append((Fraction(int(a), int(b)), factors))
        return terms

    def fm(depth):
        """A formula under `depth` binders, whose variables are `< free + depth`."""
        nonlocal quantifiers
        t = take()
        if t in ("T", "F"):
            return (t,)
        if t == "N":
            return (t, fm(depth))
        if t in ("&", "|"):
            return (t, fm(depth), fm(depth))
        if t in ("L", "Q", "K", "Z"):
            return (t, poly(depth))
        if t in ("E", "U"):
            quantifiers += 1
            return (t, fm(depth + 1))
        if t == "?":
            # A block quantifier (`ExN`/`AllN`), which the driver does not spell out.
            quantifiers += 1
            return (t,)
        raise OracleMismatch(f"unsupported answer token {t}")

    try:
        answer = fm(0)
    except IndexError as exc:
        raise OracleMismatch("truncated driver answer") from exc
    except ValueError as exc:
        raise OracleMismatch(f"malformed driver answer: {exc}") from exc
    require(pos == len(toks), "trailing tokens in driver answer")
    if toks[0] == "Q":
        require(quantifiers > 0, "answer marked quantified has no quantifier")
        return (False, None), None
    require(quantifiers == 0, "answer marked quantifier-free has a quantifier")
    return (True, answer), None


def eval_answer(f, point):
    tag = f[0]
    if tag == "T":
        return True
    if tag == "F":
        return False
    if tag == "N":
        return not eval_answer(f[1], point)
    if tag == "&":
        return eval_answer(f[1], point) and eval_answer(f[2], point)
    if tag == "|":
        return eval_answer(f[1], point) or eval_answer(f[2], point)
    value = Fraction(0)
    for coeff, factors in f[1]:
        t = coeff
        for v, e in factors:
            require(v < len(point), "answer mentions a bound or unknown variable")
            t *= point[v] ** e
        value += t
    return {"L": value < 0, "Q": value == 0, "K": value <= 0, "Z": value != 0}[tag]


def eval_lean(body, point):
    op = body["op"]
    if op == "atom":
        value = Fraction(0)
        for mono, coeff in body["terms"]:
            t = Fraction(coeff)
            for x, e in zip(point, mono):
                t *= x ** e
            value += t
        return {"eq": value == 0, "ne": value != 0, "lt": value < 0, "le": value <= 0,
                "gt": value > 0, "ge": value >= 0}[body["cmp"]]
    if op == "true":
        return True
    if op == "false":
        return False
    if op == "not":
        return not eval_lean(body["arg"], point)
    if op == "and":
        return eval_lean(body["left"], point) and eval_lean(body["right"], point)
    if op == "or":
        return eval_lean(body["left"], point) or eval_lean(body["right"], point)
    if op == "iff":
        return eval_lean(body["left"], point) == eval_lean(body["right"], point)
    raise OracleMismatch(f"unknown connective {op}")


def samples(n):
    """Fixed rational parameter points: all of them for small `n`, else a seeded subset."""
    if n == 0:
        return [()]
    points = list(itertools.product(VALUES, repeat=n))
    if len(points) <= SAMPLES:
        return points
    state, chosen = 20261211, []
    for _ in range(SAMPLES):
        state = (state * 6364136223846793005 + 1442695040888963407) % 2 ** 64
        chosen.append(points[(state >> 16) % len(points)])
    return chosen


# --- Hand-computed checks of the encoding --------------------------------

def atom(terms, cmp):
    return {"op": "atom", "terms": terms, "cmp": cmp}


# `(name, quantifier, arity, input, [(parameter point, expected truth)])`.
# They fix the variable order (a two-parameter input that is not symmetric),
# every comparison and its negation, and a non-integer rational threshold.
HAND = [
    ("order", "exists", 3, atom([[[1, 0, 1], 1], [[0, 1, 0], -1]], "eq"),
     [((0, 0), True), ((0, 1), False), ((1, 0), True), ((2, 3), True)]),
    ("lt", "exists", 2, atom([[[0, 2], 1], [[1, 0], 1]], "lt"), [((-1,), True), ((0,), False)]),
    ("le", "exists", 2, atom([[[0, 2], 1], [[1, 0], 1]], "le"), [((0,), True), ((1,), False)]),
    ("gt", "forall", 2, atom([[[0, 2], 1], [[1, 0], 1]], "gt"), [((1,), True), ((0,), False)]),
    ("ge", "forall", 2, atom([[[0, 2], 1], [[1, 0], 1]], "ge"), [((0,), True), ((-1,), False)]),
    ("ne", "forall", 2, atom([[[0, 1], 1], [[1, 0], -1]], "ne"), [((0,), False)]),
    ("half", "exists", 2,
     {"op": "and", "left": atom([[[0, 1], 2], [[0, 0], -1]], "eq"),
      "right": atom([[[1, 0], 1], [[0, 1], -1]], "gt")},
     [((1,), True), ((Fraction(2, 3),), True), ((Fraction(1, 2),), False),
      ((Fraction(1, 3),), False)]),
]


def driver_answers(stdout):
    """The driver's answer lines, without the compiler warnings it also prints."""
    return [line[4:] for line in stdout.splitlines() if line.startswith("ANS ")]


def run_driver(driver, lines):
    """One answer per line, or a mismatch on a timeout, a nonzero exit or a short batch."""
    try:
        proc = subprocess.run([driver], input="\n".join(lines) + "\n", capture_output=True,
                              text=True, timeout=TIMEOUT_S)
    except subprocess.TimeoutExpired as exc:
        raise OracleMismatch(f"driver timed out after {TIMEOUT_S}s") from exc
    require(proc.returncode == 0, f"driver exited {proc.returncode}: {proc.stderr.strip()[-200:]}")
    answers = driver_answers(proc.stdout)
    require(len(answers) == len(lines), f"driver answered {len(answers)} of {len(lines)} lines")
    return answers


def free_vars(record):
    """The free variables of the driver query for `record`."""
    return record["arity"] - 1 if record["kind"] in ("elim", "certificate") else 0


def self_test(driver):
    lines = ["VSGeneral " + " ".join(quantified([q], body, m)) for _, q, m, body, _ in HAND]
    answers = run_driver(driver, lines)
    for (name, _, m, _, expect), line in zip(HAND, answers):
        parsed, err = parse_answer(line, m - 1)
        require(parsed is not None and parsed[0], f"self-test {name}: {err or 'not quantifier-free'}")
        for point, truth in expect:
            got = eval_answer(parsed[1], [Fraction(v) for v in point])
            require(got == truth, f"self-test {name} at {point}: export {got}, expected {truth}")


# --- Checks ---------------------------------------------------------------

def query(record):
    """The driver line for a record, or `None` when it has nothing to ask."""
    kind = record["kind"]
    if kind in ("elim", "certificate"):
        if kind == "elim" and record["output"] is None:
            return None
        m = record["arity"]
        require(type(m) is int and m >= 1, "malformed arity")
        q = record["quantifier"]
        require(q in ("exists", "forall"), "malformed quantifier")
        return quantified([q], record["input"], m)
    if kind == "decide":
        qs = record["prefix"]
        return quantified(qs, record["matrix"], len(qs))
    if kind == "refutation":
        m = record["arity"]
        body = record["input"]
        if record["mode"] == "exists":
            body = {"op": "not", "arg": body}
        return quantified(["forall"] * m, body, m)
    raise OracleMismatch(f"unknown kind {kind}")


def expect_verdict(record):
    expected = record["expected"]
    require(expected in ("accept", "reject"), "malformed expected verdict")
    require(record["verdict"] == (expected == "accept"),
            f"Lean verdict {record['verdict']}, expected {expected}")


def compare(record, answer, output):
    """Whether Lean's `output` agrees with the export's answer at every sample."""
    n = record["arity"] - 1
    for point in samples(n):
        if eval_answer(answer, point) != eval_lean(output, point):
            return False, point
    return True, None


def check(record, parsed):
    kind = record["kind"]
    if kind in ("certificate", "refutation"):
        expect_verdict(record)
        # Sampling cannot always refute a false claim, so reject a label pair that
        # blesses accepting one before sampling.
        require(record["expected"] == "reject" or record["semantics"] in ("equivalent", "unsat"),
                f"expected accept with semantics {record['semantics']}")
    if parsed is None:
        return "unsupported"
    closed_qf, answer = parsed
    if not closed_qf:
        return "unsupported"
    # Open outputs are compared at sample points, which is evidence, not equivalence.
    agree = "agree" if kind == "decide" or record["arity"] == 1 else "agree-sampled"
    if kind == "elim":
        ok, point = compare(record, answer, record["output"])
        if not ok:
            raise OracleMismatch(f"export and Lean disagree at {[str(v) for v in point]}")
        return agree
    if kind == "certificate":
        ok, point = compare(record, answer, record["proposal"]["output"])
        require(ok or not record["verdict"],
                f"Lean accepted a proposal that disagrees at {[str(v) for v in point or []]}")
        if record["semantics"] == "equivalent":
            if not ok:
                raise OracleMismatch(f"equivalent proposal disagrees at {[str(v) for v in point]}")
            return agree
        return "inequivalent" if not ok else "undetected"
    # A closed query's quantifier-free answer has no free variables, so evaluate it.
    value = eval_answer(answer, [])
    if kind == "decide":
        require(record["verdict"] == value, f"Lean {record['verdict']}, export {value}")
        return "agree"
    claim = record["semantics"]
    require(value == (claim == "unsat"), f"claimed {claim}, export {value}")
    require(value or not record["verdict"], "accepted refutation of a satisfiable claim")
    return claim


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--profile", choices=("ci", "local"), default="ci")
    parser.add_argument("--seed", type=int, default=20261211)
    parser.add_argument("--failure-dir", type=Path, default=ROOT / "conformance-failures")
    args = parser.parse_args()
    try:
        driver, version = find_driver()
    except OracleMismatch as exc:
        print(f"FAIL {LIBRARY}: {exc}", file=sys.stderr)
        return 1
    if driver is None:
        if args.profile == "local":
            print(f"FAIL {LIBRARY}: the AFP Virtual_Substitution export is required", file=sys.stderr)
            return 1
        print(f"SKIP {LIBRARY}: AFP Virtual_Substitution export unavailable")
        return 0
    try:
        self_test(driver)
    except (OracleMismatch, ValueError) as exc:
        print(f"FAIL {LIBRARY}: driver self-test: {exc}", file=sys.stderr)
        return 1
    source = args.source or (DEFAULT if args.check else None)
    with (Path(source).open() if source else sys.stdin) as stream:
        records = [json.loads(line) for line in stream if line.strip()]
    lines, slots = [], []
    for record in records:
        try:
            toks = query(record)
        except (OracleMismatch, KeyError, TypeError, ValueError) as exc:
            slots.append(exc)
            continue
        slots.append(None if toks is None else len(lines))
        if toks is not None:
            lines.append("VSGeneral " + " ".join(toks))
    try:
        answers = run_driver(driver, lines)
    except OracleMismatch as exc:
        print(f"FAIL {LIBRARY}: {exc}", file=sys.stderr)
        return 1
    seen, failures, counts, limited = set(), 0, {}, []
    for record, slot in zip(records, slots):
        case = record.get("case")
        try:
            require(record.get("schema") == "hex-virtual-subst" and
                    record.get("version") == 1, "foreign schema")
            require(isinstance(case, str) and case not in seen, "duplicate or missing case")
            seen.add(case)
            if isinstance(slot, Exception):
                raise slot
            parsed, err = ((None, None) if slot is None
                           else parse_answer(answers[slot], free_vars(record)))
            result = check(record, parsed)
            if result == "unsupported":
                limited.append(f"{case}:{err or 'not quantifier-free'}" if slot is not None
                               else f"{case}:declined")
            counts[result] = counts.get(result, 0) + 1
        except (OracleMismatch, KeyError, TypeError, ValueError, ZeroDivisionError) as exc:
            failures += 1
            write_failure(args.failure_dir, library=LIBRARY, profile=args.profile,
                          seed=args.seed, case_id=f"{case}-isabelle",
                          kind=str(record.get("kind")),
                          input_record=record, lean_output=record.get("output"),
                          oracle_output=answers[slot] if isinstance(slot, int) else None,
                          oracle_name="AFP Virtual_Substitution",
                          oracle_version=f"{version}; driver {driver}", diff=str(exc))
            print(f"FAIL {case}: {exc}", file=sys.stderr)
    summary = ", ".join(f"{k}={c}" for k, c in sorted(counts.items()))
    print(f"{LIBRARY}: {len(seen)} cases, {failures} failures ({version}; {summary})")
    if limited:
        print(f"{LIBRARY}: not verified by the export (no agreement recorded): {', '.join(limited)}")
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
