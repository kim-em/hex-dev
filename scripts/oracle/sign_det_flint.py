#!/usr/bin/env python3
"""Exact independent root/sign-table oracle for rational BKR fixtures.

FLINT checks the root domain over Q, enumerates its real qqbar roots and
evaluates every query at those roots. It neither solves moment systems nor
calls the Lean Tarski producer. Complete sparse table equality detects missing
conditions even when forged counts have the correct total. The shared qqbar
adapter enforces the pinned python-flint/FLINT versions.
"""
from __future__ import annotations

import argparse
from collections import Counter
from pathlib import Path
import sys
from typing import Any

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from scripts.oracle.common import OracleMismatch, read_fixtures, write_failure
from scripts.oracle.sign_det_common import require, check_output, check_table, sign_vector, check_encoding
from scripts.oracle.real_algebraic_qqbar import QQBar, Unavailable, VERSION
from scripts.oracle.exact_roots import rational, polynomial, endpoint, root_words

DEFAULT_FIXTURE = ROOT / "conformance-fixtures/HexSignDet/sign_det.jsonl"
REQUIRED_CASES = {
    "two-roots", "negative-head", "empty-queries", "zero-root",
    "duplicate-zero-constant", "irrational-common-factor", "cubic-derivatives",
    "negative-cubic-derivatives", "high-degree-queries", "rational-scaling",
    "finite-interval", "left-half-line", "right-half-line", "many-queries",
    *(f"{name}/{suffix}" for name in ("constant", "negative-constant", "root-free",
                                    "zero-head", "repeated-head", "cancelled-head")
      for suffix in ("empty", "queries")),
    *(f"invalid-interval/{i}" for i in range(9)),
    *(f"seed-10377/{i}" for i in range(24)),
    *(f"descriptor/{name}" for name in (
        "negative-root", "positive-root", "empty-queries", "permuted-slots", "singleton-empty",
        "negative-head", "irrational", "cubic-left", "cubic-center", "cubic-right", "negative-cubic",
        "absent", "ambiguous", "empty-ambiguous", "unrealized-full", "duplicate-slot", "zero-slot",
        "large-slot", "short-signs", "bad-sign", "stale-context", "constant", "root-free",
        "zero-head", "repeated-head", "root-endpoint", "reversed-interval")),
    *(f"compare/{name}" for name in ("equal-linear-vectors", "reverse-linear", "permuted-slots",
        "shared-irrational", "distinct-irrational", "negative-head", "scaled-head",
        "foreign-endpoint", "disjoint-intervals", "overlapping-equal",
        "same-head-overlap")),
    *(f"reencode/{name}" for name in ("shared-irrational", "outside-target", "missing-root",
        "invalid-target", "foreign-endpoints")),
    *(f"cells/{name}" for name in ("unit-roots", "negative-head", "clustered",
        "shared-irrational", "constant", "root-free", "unprepared")),
}



def expected_table(data: dict[str, Any]) -> list[dict[str, Any]] | None:
    """Return exact sorted positive counts, or mathematical domain failure."""
    words = root_words(data)
    if words is None:
        return None
    counts = Counter(tuple(word) for word in words)
    return [{"signs": list(signs), "count": count} for signs, count in sorted(counts.items())]


def derivative_queries(head: Any) -> list[list[list[int]]]:
    coefficients = polynomial(head)
    while coefficients and coefficients[-1] == 0:
        coefficients.pop()
    derivatives = []
    for _ in range(max(0, len(coefficients) - 1)):
        coefficients = [i * c for i, c in enumerate(coefficients)][1:]
        derivatives.append([[c.numerator, c.denominator] for c in coefficients])
    return derivatives


def check_descriptor(data: dict[str, Any]) -> None:
    require(type(data["context"]) is int and data["context"] >= 0, "malformed descriptor context")
    derivatives = derivative_queries(data["head"])
    n = len(derivatives)
    words = root_words({**data, "queries": derivatives + data["queries"]})
    roots = data["roots"]
    if words is None:
        require(roots == {"status": "invalid-domain"}, "invalid root-list domain was accepted")
    else:
        require(roots.get("status") == "ok", "root-list construction failed")
        require(isinstance(roots.get("roots"), list), "missing full descriptor list")
        for encoding in roots["roots"]:
            check_encoding(encoding, n)
        expected_roots = [{"indices": list(range(1, n + 1)), "signs": word[:n], "replay": True}
                          for word in words]
        require(roots.get("roots") == expected_roots,
                "full descriptor list differs from exact increasing FLINT roots")
    indices, signs = data["indices"], data["signs"]
    require(isinstance(indices, list) and isinstance(signs, list), "malformed descriptor input")
    reason = None
    selected = []
    if data["context"] != 10377:
        reason = "context"
    elif words is None:
        reason = "domain"
    elif (n == 0 or len(indices) != len(signs) or
          any(type(i) is not int or not 1 <= i <= n for i in indices) or
          len(set(indices)) != len(indices) or
          any(type(v) is not int or v not in (-1, 0, 1) for v in signs)):
        reason = "malformed"
    else:
        selected = [word for word in words if [word[i - 1] for i in indices] == signs]
        if not selected:
            reason = "absent"
        elif len(selected) != 1:
            reason = "ambiguous"
    actual = data["validation"]
    if reason is not None:
        require(actual == {"status": "invalid-descriptor", "reason": reason},
                f"descriptor validity/reason differs: expected {reason}, got {actual!r}")
        return
    require(actual.get("status") == "ok" and actual.get("replay") is True,
            "valid descriptor construction/replay failed")
    word = selected[0]
    check_encoding(actual.get("completion"), n)
    require(actual["completion"].get("bindings") is True, "unbound completion")
    require(isinstance(actual.get("selected"), dict) and
            sign_vector(actual["selected"].get("signs"), len(data["queries"])) and
            actual["selected"].get("replay") is True, "malformed or unchecked selected signs")
    require(actual.get("completion") == {
        "status": "ok", "indices": list(range(1, n + 1)), "signs": word[:n],
        "replay": True, "bindings": True}, "completion changes the root or full derivative signs")
    require(actual.get("selected") == {"status": "ok", "signs": word[n:], "replay": True},
            "selected-root query signs differ from exact evaluation")


def expected_roots(head: Any, lower: Any, upper: Any) -> dict[str, Any]:
    """The full increasing descriptor list of `buildRoots` on one interval."""
    derivatives = derivative_queries(head)
    n = len(derivatives)
    words = root_words({"head": head, "lower": lower, "upper": upper, "queries": derivatives})
    if words is None:
        return {"status": "invalid-domain"}
    return {"status": "ok", "roots": [{"indices": list(range(1, n + 1)), "signs": word[:n],
                                       "replay": True, "bound": True} for word in words]}


def check_cell_roots(result: Any, n: int) -> None:
    """Strict literal types for one interval's root list, before value comparison."""
    require(isinstance(result, dict) and type(result.get("status")) is str, "malformed cell result")
    if result["status"] == "ok":
        require(isinstance(result.get("roots"), list), "missing cell descriptor list")
        for encoding in result["roots"]:
            check_encoding(encoding, n)
            require(encoding.get("bound") is True, "descriptor not bound to the requested interval")


def check_cells(data: dict[str, Any]) -> None:
    """Every interval of one head, enumerated with and without a shared moment cache."""
    require(type(data["context"]) is int and data["context"] == 10377,
            "unexpected cell enumeration context")
    cells = data["cells"]
    require(isinstance(cells, list) and all(isinstance(c, list) and len(c) == 2 for c in cells),
            "malformed cell intervals")
    expected = [expected_roots(data["head"], lower, upper) for lower, upper in cells]
    n = len(derivative_queries(data["head"]))
    for mode in ("direct", "cached"):
        if isinstance(data[mode], list):
            for result in data[mode]:
                check_cell_roots(result, n)
    require(data["direct"] == expected, "per-interval root lists differ from exact FLINT roots")
    prepared = root_words({"head": data["head"], "lower": data["lower"], "upper": data["upper"],
                           "queries": []}) is not None
    if prepared:
        require(data["cached"] == expected, "cached cell enumeration differs from exact FLINT roots")
    else:
        require(data["cached"] is None, "unprepared head was enumerated")


def selection_constraints(raw: dict[str, Any]) -> tuple[list[Any], list[int]]:
    derivatives = derivative_queries(raw["head"])
    indices, signs = raw["indices"], raw["signs"]
    require(type(raw["context"]) is int and raw["context"] == 10377 and derivatives and
            isinstance(indices, list) and all(type(i) is int and 1 <= i <= len(derivatives) for i in indices)
            and len(set(indices)) == len(indices) and sign_vector(signs, len(indices)),
            "malformed source descriptor")
    queries = [derivatives[i - 1] for i in indices]
    words = root_words({**raw, "queries": queries})
    require(words is not None and words.count(signs) == 1, "source descriptor is not uniquely realized")
    queries = [raw["head"]] + queries
    required = [0] + signs
    for boundary, sign in ((raw["lower"], 1), (raw["upper"], -1)):
        tag, value = endpoint(boundary)
        if tag == 1:
            queries.append([[(-value).numerator, value.denominator], [1, 1]])
            required.append(sign)
    return queries, required


def check_comparison(data: dict[str, Any]) -> None:
    from flint import fmpq, fmpq_poly

    lq, ls = selection_constraints(data["left"])
    rq, rs = selection_constraints(data["right"])
    actual = data["result"]
    require(actual.get("status") == "ok", "comparison construction failed")
    for flag in ("commonReplay", "leftReplay", "rightReplay"):
        require(actual.get(flag) is True, f"comparison lacks {flag}")
    def flint_poly(coefficients):
        return fmpq_poly([fmpq(c.numerator, c.denominator) for c in polynomial(coefficients)])
    left, right, head = (flint_poly(coefficients) for coefficients in
                         (data["left"]["head"], data["right"]["head"], actual["commonHead"]))
    require(not head.is_zero() and head.gcd(head.derivative()).degree() == 0 and
            (left * right) % head == 0 and head % left == 0 and head % right == 0,
            "common head is not a squarefree root union")
    derivatives = derivative_queries(actual["commonHead"])
    n = len(derivatives)
    words = root_words({"head": actual["commonHead"], "lower": "-inf", "upper": "+inf",
                        "queries": derivatives + lq + rq})
    require(words is not None, "invalid common root domain")
    li = [i for i, word in enumerate(words) if word[n:n + len(ls)] == ls]
    ri = [i for i, word in enumerate(words) if word[n + len(ls):] == rs]
    require(len(li) == len(ri) == 1, "common head loses a selected root")
    expected_order = "lt" if li[0] < ri[0] else "gt" if li[0] > ri[0] else "eq"
    require(actual.get("order") == expected_order, "comparison differs from exact numerical root order")
    require(actual.get("totalOrder") == expected_order,
            "total comparison differs from exact numerical root order")
    reverse_order = "gt" if expected_order == "lt" else "lt" if expected_order == "gt" else "eq"
    require(actual.get("reverseOrder") == reverse_order,
            "reversed total comparison differs from exact numerical root order")
    for field, index in (("leftSigns", li[0]), ("rightSigns", ri[0])):
        require(sign_vector(actual.get(field), n) and actual[field] == words[index][:n],
                f"{field} encodes a different common-head root")


def check_reencoding(data: dict[str, Any]) -> None:
    queries, signs = selection_constraints(data["source"])
    derivatives = derivative_queries(data["head"])
    n = len(derivatives)
    words = root_words({**data, "queries": derivatives + queries})
    selected = [] if words is None else [word for word in words if word[n:] == signs]
    require(len(selected) <= 1, "multiple roots satisfy a validated source descriptor")
    actual = data["result"]
    if not selected:
        require(actual == {"status": "none"}, "re-encoding accepted an invalid or absent target root")
    else:
        check_encoding(actual, n)
        require(actual.get("status") == "ok" and actual["signs"] == selected[0][:n],
                "re-encoding changes the selected root")


def check_record(record: dict[str, Any]) -> None:
    require(record.get("kind") == "result" and record.get("lib") == "HexSignDet" and
            record.get("op") in ("table", "descriptor", "compare", "reencode", "cells"),
            "unexpected sign-determination fixture record")
    data = record["value"]
    require(isinstance(data, dict) and type(data.get("schema")) is int and data["schema"] == 1,
            "unsupported sign-table schema")
    if record["op"] == "compare":
        check_comparison(data)
        return
    if record["op"] == "reencode":
        check_reencoding(data)
        return
    if record["op"] == "descriptor":
        check_descriptor(data)
        return
    if record["op"] == "cells":
        check_cells(data)
        return
    expected = expected_table(data)
    if expected is None:
        require(data.get("algebraic", "missing") is None, "invalid domain has algebraic root table")
    else:
        check_table(data.get("algebraic"), expected, len(data["queries"]))
    for mode in ("reduced", "direct"):
        check_output(data[mode], expected, len(data["queries"]))
    if len(data["queries"]) <= 4:
        require("reference" in data, "small fixture is missing full-ternary reference")
    if "reference" in data:
        check_output(data["reference"], expected, len(data["queries"]))


def check(source: str | Path | None, failure_dir: Path, profile: str, seed: int) -> int:
    seen: set[str] = set()
    failures = 0
    for record in read_fixtures(source):
        case = record["case"]
        try:
            require(case not in seen, "duplicate case")
            seen.add(case)
            check_record(record)
        except (OracleMismatch, KeyError, TypeError, ValueError, ArithmeticError) as exc:
            failures += 1
            write_failure(failure_dir, library="HexSignDet", profile=profile, seed=seed,
                          case_id=case, kind="sign-table", input_record=record,
                          lean_output=record.get("value"), oracle_output=None,
                          oracle_name="FLINT qqbar", oracle_version=VERSION, diff=str(exc))
            print(f"FAIL {case}: {exc}", file=sys.stderr)
    require(REQUIRED_CASES <= seen,
            f"incomplete sign-table fixture stream: missing {sorted(REQUIRED_CASES - seen)}")
    print(f"HexSignDet: {len(seen)} exact root/sign cases, {failures} failures ({VERSION})")
    return int(failures != 0)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--profile", choices=("ci", "local"), default="ci")
    parser.add_argument("--seed", type=int, default=10377)
    parser.add_argument("--failure-dir", type=Path, default=ROOT / "conformance-failures")
    args = parser.parse_args()
    try:
        with QQBar():
            pass
        return check(args.source or (DEFAULT_FIXTURE if args.check else None),
                     args.failure_dir, args.profile, args.seed)
    except (Unavailable, OracleMismatch, OSError, ImportError) as exc:
        print(f"FAIL HexSignDet oracle: {exc}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
