#!/usr/bin/env python3
"""Check HexCoverings univariate residues and their signs with python-flint.

Pin: python-flint 0.9.0 (FLINT's exact `qqbar` through
`scripts/oracle/real_algebraic_qqbar.py`).

Every `sat` record carries the literal sample of its model certificate: a
squarefree `m ∈ ℤ[t]`, an open dyadic interval `(lo, hi)` and coordinates
`aᵢ(t)/dᵢ`, with one sign witness per atom of the formula, in left-to-right
atom order. A witness states `scale · F = m · q + r` for the cleared
substitution `F = ∏ dᵢ^{Eᵢ} · f(a₁(t)/d₁, …)`, where `Eᵢ` is the degree of `f`
in coordinate `i`, and the sign of `f` at the sample. Independently of the
Lean checker, the oracle

* requires every atom of every record in Lean's canonical term order (nonzero
  coefficients, exponents strictly decreasing lexicographically), as the
  normalized formula is written (`coverings_z3.canonical_terms`);
* requires both endpoints to be dyadic (a power-of-two denominator in lowest
  terms), as the SPEC's literal sample requires, and not roots of `m`, as the
  replay's Tarski query requires, and `m` of degree one when every coordinate
  value is rational, as the SPEC's rational tuples are, which it decides
  exactly: `aᵢ(θ)` is rational when `aᵢ` is a constant modulo the irreducible
  factor of `m` with the isolated root;
* finds the real roots of `m` exactly with FLINT `qqbar`, requires `m` to be
  squarefree and exactly one root `θ` in `(lo, hi)`;
* computes the cleared substitution `F = ∏ dᵢ^{Eᵢ} · f(a₁(t)/d₁, …)` in
  `ℤ[t]` and requires the witness identity `scale · F = m · q + r` with
  `q ∈ ℤ[t]`: `m` divides `scale · F - r` exactly, with integer quotient, which
  is stronger than the congruence mod `m` over `ℚ[t]`, and `r` of degree below
  that of `m` (with a nonzero leading coefficient), as the emitted
  pseudo-remainder is;
* evaluates `f` exactly at the point `(a₁(θ)/d₁, …)` in `qqbar` and requires
  its sign to be the witness's sign;
* evaluates the formula from those signs and requires it to be true.

Records with another verdict carry no residues and are only counted. The
certificate of `constant-true` is also checked with six corruptions, each of
which must be rejected by the check it targets (its message is matched), so
none of these checks is vacuous: its lower endpoint moved to `-1/3`, which
still isolates the root `0` and changes no residue or sign; `m = 2t` with the
remainder `t`, congruent to `0` mod `m` over `ℚ[t]` but with no integer
quotient; the remainder `t` for `m = t`, with integer quotient `-1` but not
reduced; `m = t (t - 1)`, whose second root is the endpoint `1`; and
`m = t (t - 2)`, of degree two for a rational tuple, once with constant
coordinates and once with the first written `t/1`, whose value is still `0`.
`two-circles-model` with its first atom's terms reversed must reject too.
The algebraic
coordinates of every canonical model must carry exactly one encoding and
minimal polynomials (of degree at least two, with a positive leading
coefficient, primitive and irreducible over `ℤ`); `octic-model` with its first
coordinate's polynomial multiplied by `t`, and `constant-true` with its first
coordinate written as the root of `t` in `(-1, 1)`, carrying both a `rat` and
a `poly` encoding, or written as the root of `2 - t²` in `(1, 2)`, must
reject.

Mode: `if_available`. A missing `flint` import, or a `qqbar` adapter that is
unavailable for the installed wheel, is a SKIP unless `HEX_REQUIRE_ORACLES=1`.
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
from scripts.oracle.coverings_z3 import ORDERED, canonical_terms, order_mutation  # noqa: E402

VERSION = "python-flint 0.9.0"
DEFAULT = ROOT / "conformance-fixtures/HexCoverings/search.jsonl"
# Models with algebraic samples (degree 2, 4, 8 and 12), each with residues to check.
REQUIRED = {"circle-parabola-model", "two-circles-model", "kahan-specialization-model",
            "sphere-section", "tower4-model", "octic-model", "quartic-model",
            "fibre-dodecic-model", "random2-2", "constant-true"}
MUTATED = "constant-true"
MODEL_MUTATED = "octic-model"
MUTATIONS = 11


def require(condition, message):
    if not condition:
        raise OracleMismatch(message)


def rat(value):
    require(isinstance(value, list) and len(value) == 2 and
            all(type(v) is int for v in value) and value[1] > 0, "malformed rational")
    return Fraction(value[0], value[1])


def ints(value, what):
    require(isinstance(value, list) and all(type(c) is int for c in value), f"malformed {what}")
    return value


def atoms(body):
    """Atom term lists, left to right with repeats, as `Kernel.atomPolys`."""
    op = body["op"]
    if op == "atom":
        return [body["terms"]]
    if op in ("true", "false"):
        return []
    if op == "not":
        return atoms(body["arg"])
    if op in ("and", "or", "iff"):
        return atoms(body["left"]) + atoms(body["right"])
    raise OracleMismatch(f"unknown connective {op}")


def holds(body, signs):
    """The formula's truth value from atom signs in left-to-right order."""
    it = iter(signs)

    def go(b):
        op = b["op"]
        if op == "atom":
            s = next(it)
            return {"eq": s == 0, "ne": s != 0, "lt": s < 0, "le": s <= 0,
                    "gt": s > 0, "ge": s >= 0}[b["cmp"]]
        if op == "true":
            return True
        if op == "false":
            return False
        if op == "not":
            return not go(b["arg"])
        left = go(b["left"])
        right = go(b["right"])
        if op == "iff":
            return left == right
        return (left and right) if op == "and" else (left or right)

    return go(body)


def residue(flint, terms, coords, m):
    """`f(a₁(t)/d₁, …) mod m` over `ℚ[t]`."""
    mq = flint.fmpq_poly(m)
    xs = [flint.fmpq_poly(num) / den for num, den in coords]
    total = flint.fmpq_poly([0])
    for mono, coeff in terms:
        require(type(coeff) is int and isinstance(mono, list) and len(mono) == len(xs),
                "malformed term")
        t = flint.fmpq_poly([coeff])
        for x, e in zip(xs, mono):
            require(type(e) is int and e >= 0, "malformed exponent")
            t = (t * x ** e) % mq
        total = (total + t) % mq
    return total


def identity(flint, r, scale, terms, coords, m):
    """The witness identity `scale · F = m · q + r` holds for some `q ∈ ℤ[t]`, where
    `F = ∏ dᵢ^{Eᵢ} · f(a₁/d₁, …) ∈ ℤ[t]` is the substitution cleared by the
    denominators, `Eᵢ` the degree of the atom in coordinate `i`: `m` divides
    `scale · F - r` exactly, with an integer quotient."""
    degrees = [max((mono[i] for mono, _ in terms), default=0) for i in range(len(coords))]
    F = flint.fmpz_poly([0])
    for mono, coeff in terms:
        t = flint.fmpz_poly([coeff])
        for (num, den), e, E in zip(coords, mono, degrees):
            t = t * flint.fmpz_poly(num) ** e * den ** (E - e)
        F = F + t
    quotient, rest = divmod(flint.fmpq_poly(scale * F - flint.fmpz_poly(r)), flint.fmpq_poly(m))
    return rest == 0 and quotient.denom() == 1


def isolated(q, m, qlo, qhi):
    """The real roots of `m ∈ ℤ[t]` in `(lo, hi)`, exactly, in `qqbar`."""
    return [root for root, _ in q.roots([q.number(int(c), q.integer) for c in m], integer=True)
            if q.compare(qlo, root) < 0 and q.compare(root, qhi) < 0]


def rational(flint, q, m, qlo, qhi, nums):
    """Whether every coordinate `aᵢ(θ)/dᵢ` is rational, from the exact values: `θ` is a root
    of exactly one irreducible factor `p` of the squarefree `m`, the factor with a root in
    `(lo, hi)`, and `aᵢ(θ)` is rational exactly when `aᵢ mod p` is a constant."""
    _, factors = flint.fmpz_poly(m).factor()
    hits = [p for p, _ in factors if isolated(q, p.coeffs(), qlo, qhi)]
    require(len(hits) == 1, f"{len(hits)} factors of m with a root in the interval, not one")
    p = flint.fmpq_poly(hits[0])
    return all((flint.fmpq_poly(num) % p).degree() <= 0 for num in nums)


def check_record(flint, q, record):
    require(record.get("schema") == "hex-coverings" and record.get("version") == 1,
            "foreign schema")
    for terms in atoms(record["body"]):
        canonical_terms(terms, "a formula atom")
    if record["verdict"] != "sat":
        require(record.get("certificate") is None, "certificate on a non-sat verdict")
        return False
    n = record["arity"]
    cert = record["certificate"]
    require(isinstance(cert, dict), "missing model certificate")
    m = ints(cert["m"], "defining polynomial")
    require(len(m) >= 2 and m[-1] != 0, "constant defining polynomial")
    mz = flint.fmpz_poly(m)
    require(flint.fmpz_poly.gcd(mz, mz.derivative()).degree() == 0,
            "defining polynomial is not squarefree")
    lo, hi = rat(cert["lo"]), rat(cert["hi"])
    require(all(e.denominator & (e.denominator - 1) == 0 for e in (lo, hi)),
            "a certificate interval with an endpoint that is not dyadic")
    require(all(sum(c * e ** i for i, c in enumerate(m)) != 0 for e in (lo, hi)),
            "a root of m at an endpoint of the certificate interval")
    require(lo < hi, "empty isolating interval")
    qlo, qhi = q.number(lo), q.number(hi)
    inside = isolated(q, m, qlo, qhi)
    require(len(inside) == 1, f"interval holds {len(inside)} roots of m, not one")
    theta = inside[0]
    coords = cert["coords"]
    require(isinstance(coords, list) and len(coords) == n, "certificate arity")
    coords = [(ints(c["num"], "coordinate"), c["den"]) for c in coords]
    require(all(type(d) is int and d > 0 for _, d in coords), "nonpositive denominator")
    require(not rational(flint, q, m, qlo, qhi, [num for num, _ in coords]) or len(m) == 2,
            "a rational tuple whose defining polynomial is not of degree one")
    zero = q.number(0)

    def at_theta(coeffs, den=1):
        value = zero
        for c in reversed(coeffs):
            value = q.binary("add", q.binary("mul", value, theta), q.number(c))
        return q.binary("div", value, q.number(den))

    point = [at_theta(num, den) for num, den in coords]
    polys = atoms(record["body"])
    witnesses = cert.get("signs")
    require(isinstance(witnesses, list) and len(witnesses) == len(polys),
            "one sign witness per atom")
    signs = []
    for terms, w in zip(polys, witnesses):
        require(type(w["scale"]) is int and w["scale"] > 0, "nonpositive scale")
        require(w["sign"] in (-1, 0, 1), "malformed sign")
        R = residue(flint, terms, coords, m)
        rem = ints(w["remainder"], "remainder")
        require(identity(flint, rem, w["scale"], terms, coords, m),
                f"no integer quotient for the remainder {w['remainder']} (residue {R} mod m)")
        require(not rem or rem[-1] != 0, "a remainder with a zero leading coefficient")
        require(len(rem) < len(m), f"a remainder of degree {len(rem) - 1}, not below the degree "
                f"{len(m) - 1} of m")
        value = zero
        for mono, coeff in terms:
            t = q.number(coeff)
            for x, e in zip(point, mono):
                for _ in range(e):
                    t = q.binary("mul", t, x)
            value = q.binary("add", value, t)
        sign = q.compare(value, zero)
        sign = (sign > 0) - (sign < 0)
        require(sign == w["sign"], f"sign {w['sign']} at the sample, FLINT {sign}")
        signs.append(sign)
    require(holds(record["body"], signs), "the atom signs falsify the formula")
    return True


def mutations(line):
    """Corruptions of the `constant-true` certificate, each with the rejection it must meet
    (a substring of the oracle's message), so that each check is exercised by its own
    mutation."""
    out = []
    bad = json.loads(line)
    bad["certificate"]["lo"] = [-1, 3]
    out.append(("a non-dyadic endpoint", bad, "not dyadic"))
    bad = json.loads(line)
    bad["certificate"]["m"] = [0, 2]
    bad["certificate"]["signs"][0]["remainder"] = [0, 1]
    out.append(("a remainder with no integer quotient", bad, "no integer quotient"))
    bad = json.loads(line)
    bad["certificate"]["m"] = [0, -1, 1]
    out.append(("a root of m at an endpoint", bad, "a root of m at an endpoint"))
    bad = json.loads(line)
    bad["certificate"]["signs"][0]["remainder"] = [0, 1]
    out.append(("a remainder congruent to the residue but not reduced", bad,
                "not below the degree"))
    for what, num in (("a rational tuple with m of degree two", []),
                      ("a rational tuple written t/1 with m of degree two", [0, 1])):
        bad = json.loads(line)
        bad["certificate"]["m"] = [0, -2, 1]
        bad["certificate"]["coords"][0]["num"] = num
        out.append((what, bad, "not of degree one"))
    return out


def model_mutation(line):
    """`octic-model` with its first canonical coordinate's polynomial multiplied by `t`, which
    keeps the isolated value but is not a minimal polynomial."""
    bad = json.loads(line)
    first = bad["model"][0]
    first["poly"] = [0] + first["poly"]
    return bad


def model_mutations(line):
    """`constant-true` with its first canonical coordinate `0` written as the root of `t` in
    `(-1, 1)`, the same value but a rational coordinate in the algebraic encoding, with both
    a `rat` and a `poly` encoding, and as the root of the negated minimal polynomial `2 - t²`
    in `(1, 2)`; each with the rejection it must meet."""
    out = []
    for coord, expect in (({"poly": [0, 1], "lo": [-1, 1], "hi": [1, 1]}, "degree below two"),
                          ({"rat": [0, 1], "poly": [-2, 0, 1], "lo": [1, 1], "hi": [2, 1]},
                           "exactly one encoding"),
                          ({"poly": [2, 0, -1], "lo": [1, 1], "hi": [2, 1]},
                           "positive leading coefficient")):
        bad = json.loads(line)
        bad["model"][0] = coord
        out.append((bad, expect))
    return out


def check_model_polys(flint, record):
    """Every algebraic coordinate of the canonical model carries its minimal polynomial over
    `ℤ`, as the emitter documents: each coordinate has exactly one encoding, and a `poly` has
    degree at least two (a rational coordinate is a `rat`) and a positive leading coefficient,
    and is primitive and irreducible."""
    for coord in record.get("model") or []:
        require(isinstance(coord, dict) and set(coord) in ({"rat"}, {"poly", "lo", "hi"}),
                "a model coordinate without exactly one encoding")
        if "poly" in coord:
            p = flint.fmpz_poly(ints(coord["poly"], "minimal polynomial"))
            content, factors = p.factor()
            require(p.degree() >= 2, f"model coordinate polynomial {coord['poly']} of degree "
                    "below two: a rational coordinate in the algebraic encoding")
            require(int(p.coeffs()[-1]) > 0, f"model coordinate polynomial {coord['poly']} "
                    "without a positive leading coefficient")
            require(abs(content) == 1 and len(factors) == 1 and
                    factors[0][1] == 1, f"model coordinate polynomial {coord['poly']} is not "
                    "a minimal polynomial")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--profile", default="ci")
    parser.add_argument("--seed", type=int, default=20261211)
    parser.add_argument("--failure-dir", type=Path, default=ROOT / "conformance-failures")
    args = parser.parse_args()
    required = os.environ.get("HEX_REQUIRE_ORACLES") == "1"
    try:
        import flint
        from scripts.oracle.real_algebraic_qqbar import QQBar, Unavailable
    except ImportError:
        if required:
            print("FAIL HexCoverings: python-flint is required", file=sys.stderr)
            return 1
        print("SKIP HexCoverings: python-flint unavailable")
        return 0
    if version("python-flint") != "0.9.0":
        print(f"FAIL HexCoverings: requires {VERSION}", file=sys.stderr)
        return 1
    source = args.source or (DEFAULT if args.check else None)
    stream = Path(source).open() if source else sys.stdin
    seen, checked, failures, mutated = set(), set(), 0, 0
    try:
        with QQBar() as q:
            for line in stream:
                record = json.loads(line)
                case = record.get("case")
                try:
                    require(isinstance(case, str) and case not in seen,
                            "duplicate or missing case")
                    seen.add(case)
                    check_model_polys(flint, record)
                    if check_record(flint, q, record):
                        checked.add(case)
                    if case == MODEL_MUTATED:
                        try:
                            check_model_polys(flint, model_mutation(line))
                        except OracleMismatch:
                            mutated += 1
                        else:
                            raise OracleMismatch("the oracle accepts a model coordinate polynomial "
                                                 "that is not minimal")
                    if case == ORDERED:
                        what, bad, expect = order_mutation(line)
                        try:
                            check_record(flint, q, bad)
                        except OracleMismatch as exc:
                            require(expect in str(exc),
                                    f"{what} is rejected for another reason: {exc}")
                            mutated += 1
                        else:
                            raise OracleMismatch(f"the oracle accepts {what}")
                    if case == MUTATED:
                        for bad, expect in model_mutations(line):
                            try:
                                check_model_polys(flint, bad)
                            except OracleMismatch as exc:
                                require(expect in str(exc),
                                        f"a model mutation is rejected for another reason: {exc}")
                                mutated += 1
                            else:
                                raise OracleMismatch(f"the oracle accepts a model coordinate "
                                                     f"that should fail with {expect!r}")
                        for what, bad, expect in mutations(line):
                            try:
                                check_record(flint, q, bad)
                            except OracleMismatch as exc:
                                if expect not in str(exc):
                                    raise OracleMismatch(
                                        f"{what} is rejected for another reason: {exc}") from exc
                                mutated += 1
                            else:
                                raise OracleMismatch(f"the oracle accepts {what}")
                except (OracleMismatch, KeyError, TypeError, ValueError, ArithmeticError) as exc:
                    failures += 1
                    write_failure(args.failure_dir, library="HexCoverings", profile=args.profile,
                                  seed=args.seed, case_id=f"{case}-flint", kind="residue",
                                  input_record=record, lean_output=record.get("certificate"),
                                  oracle_output=None, oracle_name="python-flint qqbar",
                                  oracle_version=VERSION, diff=str(exc))
                    print(f"FAIL {case}: {exc}", file=sys.stderr)
    except Unavailable as exc:
        if required:
            print(f"FAIL HexCoverings: {exc}", file=sys.stderr)
            return 1
        print(f"SKIP HexCoverings: {exc}")
        return 0
    finally:
        if source:
            stream.close()
    missing = REQUIRED - checked
    if missing:
        failures += 1
        print(f"FAIL missing residue cases: {sorted(missing)}", file=sys.stderr)
    if mutated != MUTATIONS:
        failures += 1
        print(f"FAIL {mutated} of {MUTATIONS} mutations rejected", file=sys.stderr)
    print(f"HexCoverings: {len(seen)} cases, residues of {len(checked)} models, "
          f"{mutated} mutations rejected, {failures} failures ({VERSION})")
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
