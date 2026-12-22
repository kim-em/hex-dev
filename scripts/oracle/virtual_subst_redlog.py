#!/usr/bin/env python3
"""Check HexVirtualSubst fixtures with Redlog (REDUCE `rlqe`, context `ofsf`).

Pin: the reduce-algebra source snapshot 2026-03-08 built as text-only CSL REDUCE
by `scripts/oracle/setup_virtual_subst_redlog.sh`, with Redlog's default
switches after `load_package redlog; rlset ofsf;`.

Every check is a closed sentence, which `rlqe` must reduce to `true` or `false`:

- `elim`: the universal closure of `output <-> Q x, input`, which must be `true`;
- `decide`: the sentence itself, which must match Lean's verdict;
- `certificate`: the universal closure of `proposal <-> Q x, input`, which must be
  `true` for an `equivalent` proposal and `false` for an `inequivalent` one;
  Lean's verdict must be the intended one, and Lean must not accept an
  inequivalent proposal whatever its label;
- `refutation`: `forall vars, not input` (mode `exists`) or `forall vars, input`
  (mode `forall`), which must be `true` exactly when the claim is `unsat`, and
  Lean must not accept a refutation of a satisfiable claim. For an accepted
  refutation every weakening step is checked too: `forall params, (ex x, D) -> W`
  for an elimination of `D` to `W`, and `forall vars, D -> W` and
  `forall vars, not W` for a leaf whose rule reads the conjuncts `W` of `D`.

An answer that is not a truth value is `unsupported` and a timeout (60 s per
query, 180 s for a `local` record) is `exhausted`, never agreement or
disagreement; both are listed by case. A declined `elim` record, whose input
lies outside Lean's supported fragment, is `unsupported`. A crash, a nonzero
exit or a malformed answer is a failure.
A record of the `local` fixture (`conformance-fixtures/HexVirtualSubst/local.jsonl`,
profile `local`), which holds the seeded eliminations pinned Z3 does not decide
but Redlog did in the recorded campaign (#12201), must be decided: Redlog is its only checker, so there an `unsupported`
or `exhausted` outcome is a failure too.

Mode: `required` in CI and for the local campaign. A missing `redcsl` is a
failure under `--profile local` or with `--require-oracles`, which
`scripts/ci/run_oracles.sh` passes under `HEX_REQUIRE_ORACLES=1`, and otherwise
a SKIP. CI installs it with `scripts/oracle/setup_virtual_subst_redlog.sh`. The
launcher is `HEX_REDCSL`, reported as unpinned, or else the setup script's
install, whose `VERSION` stamp must name the pinned snapshot.
"""

from __future__ import annotations

import argparse
import json
import os
import re
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.oracle.common import OracleMismatch, write_failure  # noqa: E402

SNAPSHOT = "2026-03-08"
VERSION = f"REDUCE CSL snapshot {SNAPSHOT}, Redlog ofsf"
LIBRARY = "HexVirtualSubst"
DEFAULT = ROOT / "conformance-fixtures/HexVirtualSubst/elim.jsonl"
TIMEOUT_S = 60
# A `local` record must be decided, and Redlog is its only checker; random-28
# takes about 50 s on the measurement host, so these queries get more room.
LOCAL_TIMEOUT_S = 180


def require(condition, message):
    if not condition:
        raise OracleMismatch(message)


def find_redcsl():
    """The launcher and its provenance: `HEX_REDCSL`, else the pinned install."""
    explicit = os.environ.get("HEX_REDCSL")
    if explicit:
        explicit = os.path.abspath(explicit)
        ok = os.access(explicit, os.X_OK)
        return (explicit, f"HEX_REDCSL={explicit} (unpinned)") if ok else (None, None)
    opt = Path(os.environ.get("HEX_TOOLS_OPT", Path.home() / "hex-tools/opt")).resolve()
    default = opt / f"reduce-{SNAPSHOT}" / "redcsl"
    stamp = default.parent / "VERSION"
    if not (os.access(default, os.X_OK) and stamp.is_file()):
        return None, None
    require(stamp.read_text().split()[:1] == [SNAPSHOT], f"{stamp} does not record {SNAPSHOT}")
    return str(default), VERSION


def poly(terms, xs):
    require(isinstance(terms, list), "malformed terms")
    if not terms:
        return "0"
    out = []
    for mono, coeff in terms:
        require(type(coeff) is int and len(mono) == len(xs), "malformed term")
        factors = [f"({coeff})"]
        for x, e in zip(xs, mono):
            require(type(e) is int and e >= 0, "malformed exponent")
            if e:
                factors.append(f"{x}^{e}")
        out.append("*".join(factors))
    return "(" + " + ".join(out) + ")"


CMP = {"eq": "=", "ne": "<>", "lt": "<", "le": "<=", "gt": ">", "ge": ">="}


def formula(body, xs):
    op = body["op"]
    if op == "atom":
        return f"({poly(body['terms'], xs)} {CMP[body['cmp']]} 0)"
    if op == "true":
        return "true"
    if op == "false":
        return "false"
    if op == "not":
        return f"(not {formula(body['arg'], xs)})"
    if op in ("and", "or"):
        return f"({formula(body['left'], xs)} {op} {formula(body['right'], xs)})"
    if op == "iff":
        return f"({formula(body['left'], xs)} equiv {formula(body['right'], xs)})"
    raise OracleMismatch(f"unknown connective {op}")


def close(q, xs, f):
    for x in reversed(xs):
        f = f"{'ex' if q == 'exists' else 'all'}({x}, {f})"
    return f


def elim_sentence(record, output):
    n1 = record["arity"]
    require(type(n1) is int and n1 >= 1, "malformed arity")
    xs = [f"x{i}" for i in range(n1)]
    q = record["quantifier"]
    require(q in ("exists", "forall"), "malformed quantifier")
    phi = formula(record["input"], xs)
    psi = formula(output, xs[:-1])
    inner = f"{'ex' if q == 'exists' else 'all'}({xs[-1]}, {phi})"
    return close("forall", xs[:-1], f"({psi} equiv {inner})")


def decide_sentence(record):
    qs = record["prefix"]
    require(isinstance(qs, list) and all(q in ("exists", "forall") for q in qs), "malformed prefix")
    xs = [f"x{i}" for i in range(len(qs))]
    f = formula(record["matrix"], xs)
    for x, q in reversed(list(zip(xs, qs))):
        f = f"{'ex' if q == 'exists' else 'all'}({x}, {f})"
    return f


def refutation_sentence(record):
    n1 = record["arity"]
    require(type(n1) is int and n1 >= 1, "malformed arity")
    xs = [f"x{i}" for i in range(n1)]
    phi = formula(record["input"], xs)
    mode = record["mode"]
    require(mode in ("exists", "forall"), "malformed mode")
    return close("forall", xs, f"(not {phi})" if mode == "exists" else phi)


class Exhausted(Exception):
    """Redlog ran out of time; an outcome, never a truth value."""


def rlqe(redcsl, sentence, timeout=TIMEOUT_S):
    """`True` or `False`, or `None` when Redlog returns the sentence still
    quantified. A timeout raises `Exhausted`; a crash, a nonzero exit, a missing
    answer line or any other answer raises `OracleMismatch`."""
    script = (
        "off nat$ load_package redlog$ rlset ofsf$\n"
        f"hexresult := rlqe({sentence})$\n"
        'write "@@", hexresult$\n'
        "quit$\n"
    )
    try:
        proc = subprocess.run([redcsl, "-w"], input=script, capture_output=True, text=True,
                              timeout=timeout)
    except subprocess.TimeoutExpired as exc:
        raise Exhausted(f"no answer within {timeout}s") from exc
    require(proc.returncode == 0, f"redcsl exited {proc.returncode}: {proc.stderr.strip()[-200:]}")
    answers = [line.strip()[2:].strip().rstrip("$").strip()
               for line in proc.stdout.splitlines() if line.strip().startswith("@@")]
    require(len(answers) == 1, f"expected one answer line, got {len(answers)}")
    if answers[0] in ("true", "false"):
        return answers[0] == "true"
    # A closed sentence can only come back partially eliminated, so anything else
    # must be a complete formula that still carries a quantifier.
    require(well_formed(answers[0]) and re.search(r"\b(ex|all)\s*\(", answers[0]),
            f"malformed answer {answers[0][:80]!r}")
    return None


TOKEN = re.compile(r"\s*(\*\*|<=|>=|<>|[A-Za-z_][A-Za-z0-9_]*|[0-9]+|[-+*/^=<>(),])")
RELATIONS = {"=", "<>", "<", "<=", ">", ">="}
JUNCTORS = {"and", "or", "impl", "repl", "equiv"}


def well_formed(text):
    """Whether `text` parses as a complete closed Redlog formula in its linear
    output form: connectives, `ex`/`all` binders and polynomial relations whose
    variables are all bound."""
    toks, pos = [], 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m or not m.group(1):
            return False if text[pos:].strip() else bool(toks) and parse_formula(toks)
        toks.append(m.group(1))
        pos = m.end()
    return parse_formula(toks)


def parse_formula(toks):
    pos = 0

    def peek():
        return toks[pos] if pos < len(toks) else None

    def eat(t):
        nonlocal pos
        if peek() != t:
            raise ValueError(t)
        pos += 1

    def ident():
        nonlocal pos
        t = peek()
        if t is None or not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", t) or t in JUNCTORS:
            raise ValueError("identifier")
        pos += 1
        return t

    # The query is closed, so every variable must be bound by an enclosing binder.
    def formula(bound):
        nonlocal pos
        unary(bound)
        while peek() in JUNCTORS:
            pos += 1
            unary(bound)

    def unary(bound):
        nonlocal pos
        t = peek()
        if t == "not":
            pos += 1
            return unary(bound)
        if t in ("true", "false"):
            pos += 1
            return
        if t in ("ex", "all") and pos + 1 < len(toks) and toks[pos + 1] == "(":
            pos += 2
            x = ident()
            eat(",")
            formula(bound | {x})
            eat(")")
            return
        if t == "(":
            saved = pos
            try:
                pos += 1
                formula(bound)
                eat(")")
                return
            except ValueError:
                pos = saved
        term(bound)
        if peek() not in RELATIONS:
            raise ValueError("relation")
        pos += 1
        term(bound)

    def term(bound):
        nonlocal pos
        if peek() in ("-", "+"):
            pos += 1
        factor(bound)
        while peek() in ("+", "-", "*", "/"):
            pos += 1
            factor(bound)

    def factor(bound):
        nonlocal pos
        t = peek()
        if t is None:
            raise ValueError("operand")
        if t == "(":
            pos += 1
            term(bound)
            eat(")")
        elif t in ("-", "+"):
            pos += 1
            factor(bound)
        elif t.isdigit():
            pos += 1
        elif ident() not in bound:
            raise ValueError("free variable")
        if peek() in ("**", "^"):
            pos += 1
            if peek() is None or not peek().isdigit():
                raise ValueError("exponent")
            pos += 1

    try:
        formula(frozenset())
    except ValueError:
        return False
    return pos == len(toks)


def check_steps(redcsl, record, timeout):
    """The weakening steps of an accepted refutation: each `elim` output follows from
    the quantified conjunction, and each leaf's premises follow from its context and
    are refuted. Returns whether every step was decided."""
    decided = True
    for k, step in enumerate(record["steps"]):
        m = step["arity"]
        require(type(m) is int and m >= 0, "malformed step arity")
        xs = [f"x{i}" for i in range(m)]
        d = formula(step["context"], xs)
        if step["step"] == "elim":
            require(m >= 1, "elimination at arity zero")
            w = formula(step["output"], xs[:-1])
            queries = [close("forall", xs[:-1], f"((ex({xs[-1]}, {d})) impl {w})")]
        else:
            require(step["step"] == "leaf", "unknown step")
            require(step["accepted"] is True, f"step {k}: leaf rejected in an accepted tree")
            w = formula(step["premises"], xs)
            queries = [close("forall", xs, f"({d} impl {w})"), close("forall", xs, f"(not {w})")]
        for sentence in queries:
            answer = rlqe(redcsl, sentence, timeout)
            if answer is None:
                decided = False
            else:
                require(answer, f"step {k} ({step['step']}) fails: {sentence}")
    return decided


def expect_verdict(record):
    expected = record["expected"]
    require(expected in ("accept", "reject"), "malformed expected verdict")
    require(record["verdict"] == (expected == "accept"),
            f"Lean verdict {record['verdict']}, expected {expected}")


def check(redcsl, record):
    timeout = LOCAL_TIMEOUT_S if record.get("profile") == "local" else TIMEOUT_S
    kind = record["kind"]
    if kind == "elim":
        if record["output"] is None:
            return "unsupported"
        answer = rlqe(redcsl, elim_sentence(record, record["output"]), timeout)
        if answer is None:
            return "unsupported"
        require(answer, "Redlog: output is not equivalent")
        return "equivalent"
    if kind == "decide":
        answer = rlqe(redcsl, decide_sentence(record), timeout)
        if answer is None:
            return "unsupported"
        require(record["verdict"] == answer, f"Lean {record['verdict']}, Redlog {answer}")
        return "agree"
    if kind == "certificate":
        expect_verdict(record)
        answer = rlqe(redcsl, elim_sentence(record, record["proposal"]["output"]), timeout)
        if answer is None:
            return "unsupported"
        claim = record["semantics"]
        require(claim in ("equivalent", "inequivalent"), "malformed semantics")
        require(answer == (claim == "equivalent"), f"claimed {claim}, Redlog {answer}")
        require(answer or not record["verdict"], "Lean accepted an inequivalent proposal")
        return claim
    if kind == "refutation":
        expect_verdict(record)
        answer = rlqe(redcsl, refutation_sentence(record), timeout)
        if answer is None:
            return "unsupported"
        claim = record["semantics"]
        require(claim in ("sat", "unsat"), "malformed semantics")
        require(answer == (claim == "unsat"), f"claimed {claim}, Redlog {answer}")
        require(answer or not record["verdict"], "accepted refutation of a false claim")
        if record["verdict"] and not check_steps(redcsl, record, timeout):
            return "unsat/steps-undecided"
        return claim
    raise OracleMismatch(f"unknown kind {kind}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--profile", choices=("ci", "local"), default="ci")
    parser.add_argument("--require-oracles", action="store_true",
                        help="fail, rather than skip, when redcsl is unavailable")
    parser.add_argument("--seed", type=int, default=20261211)
    parser.add_argument("--failure-dir", type=Path, default=ROOT / "conformance-failures")
    args = parser.parse_args()
    try:
        redcsl, version = find_redcsl()
    except OracleMismatch as exc:
        print(f"FAIL {LIBRARY}: {exc}", file=sys.stderr)
        return 1
    if redcsl is None:
        if args.profile == "local" or args.require_oracles:
            print(f"FAIL {LIBRARY}: Redlog (redcsl) is required", file=sys.stderr)
            return 1
        print(f"SKIP {LIBRARY}: Redlog (redcsl) unavailable")
        return 0
    source = args.source or (DEFAULT if args.check else None)
    stream = Path(source).open() if source else sys.stdin
    seen, failures, counts, limited = set(), 0, {}, []
    try:
        for line in stream:
            record = json.loads(line)
            case = record.get("case")
            try:
                require(record.get("schema") == "hex-virtual-subst" and
                        record.get("version") == 1, "foreign schema")
                require(isinstance(case, str) and case not in seen, "duplicate or missing case")
                seen.add(case)
                try:
                    result = check(redcsl, record)
                except Exhausted:
                    result = "exhausted"
                if result in ("unsupported", "exhausted") or "undecided" in result:
                    require(record.get("profile") != "local",
                            f"a local-fixture record must be decided ({result})")
                    limited.append(f"{case}:{result}")
                counts[result] = counts.get(result, 0) + 1
            except (OracleMismatch, KeyError, TypeError, ValueError) as exc:
                failures += 1
                write_failure(args.failure_dir, library=LIBRARY, profile=args.profile,
                              seed=args.seed, case_id=f"{case}-redlog",
                              kind=str(record.get("kind")),
                              input_record=record, lean_output=record.get("output"),
                              oracle_output=None, oracle_name="Redlog",
                              oracle_version=f"{version}; launcher {redcsl}", diff=str(exc))
                print(f"FAIL {case}: {exc}", file=sys.stderr)
    finally:
        if source:
            stream.close()
    summary = ", ".join(f"{k}={c}" for k, c in sorted(counts.items()))
    print(f"{LIBRARY}: {len(seen)} cases, {failures} failures ({version}; {summary})")
    if limited:
        print(f"{LIBRARY}: not verified by Redlog (no agreement recorded): {', '.join(limited)}")
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
