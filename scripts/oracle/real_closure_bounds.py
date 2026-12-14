#!/usr/bin/env python3
"""Check the finite bound search against exact Cauchy thresholds.

The search tries the dyadic candidates `2^j`, `1 <= j <= 2(n+1)`, then the
coefficient-height candidate `2 + sum_{i<n} |a_i|`."""

from fractions import Fraction
import json
import sys


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def expected_bound(coefficients: list[str]) -> Fraction | None:
    if not coefficients:
        return None
    values = [Fraction(value) for value in coefficients]
    degree = len(values) - 1
    # Independent formula: B must exceed 1 + max |a_i/a_n|.
    threshold = 1 + max((abs(value / values[-1]) for value in values[:-1]), default=0)
    candidates = [Fraction(2**exponent) for exponent in range(1, 2 * (degree + 1) + 1)]
    candidates.append(2 + sum(abs(value) for value in values[:-1]))
    return next((value for value in candidates if value > threshold), None)


def leading(value, depth: int):
    """Iterated Laurent valuation and rational leading coefficient."""
    if depth == 0:
        coefficient = Fraction(value)
        return ((), coefficient) if coefficient else None
    require(set(value) == {"num", "den"}, "invalid fraction fields")
    terms = []
    for polynomial in (value["num"], value["den"]):
        terms.append(next(((index, signature) for index, coefficient in enumerate(polynomial)
                           if (signature := leading(coefficient, depth - 1)) is not None), None))
    numerator, denominator = terms
    require(denominator is not None, "zero denominator")
    if numerator is None:
        return None
    ni, (nv, nc) = numerator
    di, (dv, dc) = denominator
    return ((ni - di,) + tuple(a - b for a, b in zip(nv, dv)), nc / dc)


def constant(n: int, depth: int):
    """The integer `n` as an element of the depth-`depth` fraction field."""
    if depth == 0:
        return Fraction(n)
    return {"num": [constant(n, depth - 1)], "den": [constant(1, depth - 1)]}


def poly_add(p, q, depth: int):
    size = max(len(p), len(q))
    zero = constant(0, depth)
    return [add(p[i] if i < len(p) else zero, q[i] if i < len(q) else zero, depth)
            for i in range(size)]


def poly_mul(p, q, depth: int):
    if not p or not q:
        return []
    out = [constant(0, depth)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] = add(out[i + j], mul(a, b, depth), depth)
    return out


def add(a, b, depth: int):
    if depth == 0:
        return Fraction(a) + Fraction(b)
    return {"num": poly_add(poly_mul(a["num"], b["den"], depth - 1),
                           poly_mul(b["num"], a["den"], depth - 1), depth - 1),
            "den": poly_mul(a["den"], b["den"], depth - 1)}


def mul(a, b, depth: int):
    if depth == 0:
        return Fraction(a) * Fraction(b)
    return {"num": poly_mul(a["num"], b["num"], depth - 1),
            "den": poly_mul(a["den"], b["den"], depth - 1)}


def neg(a, depth: int):
    return mul(constant(-1, depth), a, depth)


def sign(a, depth: int) -> int:
    signature = leading(a, depth)
    if signature is None:
        return 0
    return 1 if signature[1] > 0 else -1


def absolute(a, depth: int):
    return neg(a, depth) if sign(a, depth) < 0 else a


def inverse(a, depth: int):
    require(sign(a, depth) != 0, "division by zero")
    if depth == 0:
        return 1 / Fraction(a)
    return {"num": a["den"], "den": a["num"]}


def infinitesimal_bound(coefficients, depth: int):
    """The first accepted candidate, decided exactly in the fraction field.

    As for rationals, `B` must exceed `1 + max |a_i / a_n|`; ties between
    leading terms are resolved by the higher-order terms."""
    require(depth in (1, 2), "unsupported infinitesimal depth")
    if not coefficients:
        return None
    require(sign(coefficients[-1], depth) != 0, "zero leading coefficient")
    lead = inverse(absolute(coefficients[-1], depth), depth)
    thresholds = [add(constant(1, depth), mul(absolute(c, depth), lead, depth), depth)
                  for c in coefficients[:-1]] or [constant(1, depth)]

    def accepted(bound) -> bool:
        return all(sign(add(bound, neg(t, depth), depth), depth) > 0 for t in thresholds)

    for exponent in range(1, 2 * len(coefficients) + 1):
        if accepted(bound := constant(2**exponent, depth)):
            return bound
    height = constant(2, depth)
    for coefficient in coefficients[:-1]:
        height = add(height, absolute(coefficient, depth), depth)
    return height if accepted(height) else None


def render(value) -> str:
    return json.dumps(value, default=str)


def verify(fixtures: list[dict]) -> None:
    require(bool(fixtures), "no fixtures")
    require(len({fixture["name"] for fixture in fixtures}) == len(fixtures), "duplicate fixture")
    for fixture in fixtures:
        if fixture["kind"] == "rational":
            expected = expected_bound(fixture["coefficients"])
            actual = Fraction(fixture["bound"]) if fixture["bound"] is not None else None
            require(actual == expected, f"{fixture['name']}: got {actual}, expected {expected}")
            continue
        require(fixture["kind"] == "infinitesimal", "unknown fixture kind")
        depth = fixture["depth"]
        expected = infinitesimal_bound(fixture["coefficients"], depth)
        actual = fixture["bound"]
        same = (actual is None and expected is None) or (
            actual is not None and expected is not None and
            sign(add(actual, neg(expected, depth), depth), depth) == 0)
        require(same, f"{fixture['name']}: got {render(actual)}, expected {render(expected)}")


def main() -> None:
    fixtures = [json.loads(line) for line in sys.stdin if line.strip()]
    verify(fixtures)
    print(f"verified {len(fixtures)} finite-bound fixtures")


if __name__ == "__main__":
    main()
