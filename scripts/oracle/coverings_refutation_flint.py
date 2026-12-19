#!/usr/bin/env python3
"""Check exported HexCoverings refutation certificates with python-flint.

Pin: python-flint 0.9.0 (FLINT 3.6.0 `qqbar` through
`scripts/oracle/real_algebraic_qqbar.py`, and `fmpz_mpoly`).

Each `refutation` record (`hexcoverings_emit_fixtures refutations`) carries the
covering certificate that `Covering.refutationAuto` exported for an `unsat`
corpus case, with its operator and Lean's `checkRefutationWith` verdict. A
covering of level `k + 1` lists its family (integer polynomials in
`x₀, …, x_k`), its product identities, its chain of boundary points (a family
member with a root index), its children (sections and sectors over chain
indices, each with a subfamily, a point and either atom evidence or a nested
covering) and the assignment of chain cells to children. Every point is a
literal sample `(m, lo, hi, aᵢ/dᵢ)` with the root counts Lean derived from its
facts.

The oracle decides the certificate's claims itself, from the formula and the
literal data, and never runs Lean code. With exact real algebraic numbers
(FLINT `qqbar`) it

* requires every formula atom in Lean's canonical term order (nonzero
  coefficients, exponents strictly decreasing lexicographically), since Lean
  compares atom term lists themselves;
* requires every sample's `m` to be squarefree with exactly one root `θ` in
  `(lo, hi)`, no root at either endpoint (as the replay's Tarski query
  requires), both endpoints dyadic (a power-of-two denominator in lowest
  terms), and `m` of degree one when every coordinate value is rational, as the
  SPEC's literal sample requires, decided exactly (`aᵢ(θ)` is rational when
  `aᵢ` is a constant modulo the irreducible factor of `m` with the isolated
  root), and takes the point `(aᵢ(θ)/dᵢ)`;
* recomputes the root counts of a polynomial of level `j` at a point (whether
  its specialization in `x_{j-1}` over the point's prefix is the zero
  polynomial, its distinct real roots, how many lie below the point's
  coordinate, and whether the coordinate is one) by `qqbar` roots of the
  specialized polynomial. Every count Lean emitted must equal the oracle's, and
  every count a check below reads must be among those Lean emitted, keyed by
  the same level and the same term list in the same order (Lean's `lookup`
  compares the lists themselves), so a point
  without the evidence for a claim rejects; the required families alone treat
  a missing count as a root, which only adds requirements, as the SPEC's rule
  does;
* checks with those counts that every point lies in each ancestor cell, that
  each chain point is the stated root of its defining polynomial and lies
  strictly above the previous one's root, that every child point lies in its
  cell, that no member of a sector's subfamily nonzero over it has a root
  inside it (by the counts at the bounding chain points, or at the child's own
  point when the sector is unbounded on both sides), under McCallum's operator
  that every member of a child specializes to a nonzero polynomial in the last
  coordinate over the child's point (Collins' imposes no such condition), and
  that the assignment covers every chain cell by a child containing it;
* at each conflict, evaluates exactly at the point every atom that has
  evidence and requires the stated sign, requires each stated factorization
  `c · f = d · ∏ gᵢ^{eᵢ}` of a nonzero atom over subfamily members of the path
  to hold exactly in `ℤ[x]`, and requires the formula to be false under those
  signs, the other atoms unknown.

With `fmpz_mpoly` it recomputes the required families of each covering by the
SPEC's rule, in the order in which `Covering.required` enumerates them
(singletons of child members, then of defining polynomials, then the pairs at
bounds and of consecutive chain points), and the projection of each under the
record's operator; under Collins' operator it skips both over `ℝ⁰`, where Lean
checks no projection. Under McCallum's operator it computes McCallum's projection:
the members must have positive degree in the main variable and pass the
replay's basis check one base coordinate `x_j` at a time (every nonzero
coefficient of degree at most 4 in `x_j`, and some coefficient free of `x_j`
or some two with a nonzero resultant in `x_j`, which is stronger than constant
content), and `Res(f, ∂f)` for each member of degree at least two and
`Res(f, g)` for the pair must be nonzero.
The projection's members are, per family, the nonzero coefficients of each
member (constant first) and then those resultants, the distinct ones over all
families in that order. Resultants are FLINT's, the Sylvester determinant
with the rows of `f` first, which is the convention of Hex's principal
subresultant coefficient at index 0 (`coeffMatrixAt` is the transpose of the
Sylvester matrix). Above `x₀` the covering's product identities must match
those members one to one and in order, each `c · q = d · ∏ gᵢ^{eᵢ}` holding
exactly, signs included, over subfamily members of the path.

Under Collins' operator the projection of a singleton `{f}` is Collins': with `T`
the distinct reducta of `f` in its main variable (truncations below
`0, 1, …, deg f + 1`), the coefficients `r_0, …, r_{deg r}` of each `r ∈ T`, the
principal subresultant coefficients of each `r` with its derivative, and those
of `T[i]` and `T[j]` for `i ≤ j`, in that order; that of a pair `{q, d}`, `q`
before `d`, is the principal subresultant coefficients of every reductum of `q`
with every reductum of `d`. Each family contributes its distinct nonzero members
in that order, and the projection is the distinct ones over all families. A
principal subresultant coefficient of index `j` of `f, g` of degrees `m, n` is the
determinant of the `(m + n - 2j)`-square matrix of the coefficients of
`x^{n-j-1} f, …, f, x^{m-j-1} g, …, g` at the degrees `m + n - j - 1, …, j`,
computed by fraction-free elimination over `ℤ[x₀, …]`, the empty matrix giving
`1`; four hand-worked lists of them, one with FLINT's resultant, three of
reductum pairs, and a pair-only member from two proper reducta in a required
projection must agree (`psc_cases`). Above `x₀` the product identities must match these members one
to one and in order, as for McCallum's; over `ℝ⁰` none are checked, and Collins'
projection refuses no family.

Every `unsat` record of the search stream (`search.jsonl`, `--search`) must have
a refutation record with the same case, arity, formula and operator, and every
refutation record an `unsat` search record, and no case may repeat in either
stream, whatever its verdict, so a case cannot drop out of this stream while
the search stream still reports its checked export; a missing, an extra, a
different and a duplicate record, and a duplicate with another verdict, must
each be detected (`matcher_cases`).

The internal witnesses of Lean's checker (remainder sequences, Tarski
certificates and subresultant-chain certificates) are not emitted; the oracle
recomputes the facts they establish. The emitter calls
`Covering.refutationAuto`, which falls back to Collins' projection whenever the
McCallum export fails or its replay rejects the exported certificate (for
example when McCallum's projection refuses a required family, a product does
not factor over the path, a resultant larger than `replayDetSize` has no
accepted chain certificate, or a member is nullified over a child's point).
In the committed fixtures every unsatisfiable case of `Corpus.all` exports
McCallum's. The cases of `Corpus.fallback` fall back: `nullified-plane`
(`a c + b > 0 ∧ a = 0 ∧ b = 0 ∧ c < 1`, whose `a c + b` vanishes identically
over `a = b = 0`, so McCallum's certificate is rejected), and `quintic-line`
(`y = x⁵ ∧ y > x + 1 ∧ 0 < x < 1`) and `quintic-squares`
(`y² = x⁵ + 1 ∧ y² > x⁵ + 2`), whose constant coefficient in `y`, of degree 5 in
`x`, makes McCallum's projection refuse the member. These three must carry Collins' operator and the
other cases in `REQUIRED` McCallum's, so neither operator's required coverage
is lost unnoticed; other cases may carry either. `nullified-plane` must have a
child sector unbounded on both sides, and `quintic-line` a projection member
that only a required pair contributes (the resultant of `y - x⁵` and
`y - x - 1`). Each of the three Collins certificates is mutated in the
projection identities of its last covering above `x₀` that has at least two
(the first one's scale doubled, the last two exchanged, the last dropped), for
`quintic-line` in the identity of its first pair-only member (its scale
doubled), for `nullified-plane` by removing the count of a member at the point
of its unbounded sector, and relabelled McCallum's, and each must reject with
the message of the check it targets, the relabelled one with McCallum's
nullification or degree-bound check (`collins_mutations`). One
small certificate is also mutated (an atom sign, a root index, the scales of
every product identity, the sign of one, a dropped product identity, an
assignment, a chain point moved off its root, a chain point without its
counts, a count keyed by its terms in another order, an isolating interval
with an endpoint that is not dyadic, a defining polynomial with a root at an
endpoint, a rational tuple with a defining polynomial of degree two, written
once with constant coordinates and once with a coordinate `t/1` of value `0`,
and a formula atom with its terms in another order) and each mutation
must reject, the four aimed at a sample check with that check's message; two
primitive members that the basis check refuses (`basis_cases`)
must reject too, so the oracle is not vacuous.

Mode: `if_available`. A missing `flint` import, or a `qqbar` adapter that is
unavailable for the installed wheel, is a SKIP unless `HEX_REQUIRE_ORACLES=1`.
"""

from __future__ import annotations

import argparse
import copy
from fractions import Fraction
from importlib.metadata import version
import json
import os
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.oracle.common import OracleMismatch, write_failure  # noqa: E402
from scripts.oracle.coverings_flint import isolated, rational  # noqa: E402

VERSION = "python-flint 0.9.0"
DEFAULT = ROOT / "conformance-fixtures/HexCoverings/refutations.jsonl"
SEARCH = ROOT / "conformance-fixtures/HexCoverings/search.jsonl"
# Refutations over two and three variables, with algebraic chain points, and the certificate
# the mutations corrupt.
REQUIRED = {"circle-parabola", "two-circles", "kahan-specialization", "tower8", "octic",
            "quartic", "fibre-dodecic", "sphere-product", "random3-6", "sum-squares-negative"}
# The mutated certificate, required above, so the mutations always run.
MUTATED = "sum-squares-negative"
MUTATIONS = 14
# The refutations that fall back to Collins' projection (`Corpus.fallback`), each required to
# carry Collins' operator, with the rejection McCallum's checks give it when it is relabelled
# McCallum's (a member nullified over a child's point, or a coefficient above the replay's
# degree bound), whether it must have a projection member that only a required pair
# contributes, and whether it must have a child sector unbounded on both sides.
COLLINS = {"nullified-plane": ("vanishes at a child point", False, True),
           "quintic-line": ("of degree 5 in x0", True, False),
           "quintic-squares": ("of degree 5 in x0", False, False)}
# Four per case, the pair-only one of `quintic-line` and the unbounded-sector one of
# `nullified-plane`; a literal, so dropping a flag above fails the count.
COLLINS_MUTATIONS = 14
REQUIRED |= set(COLLINS)
# Lean's replay refuses a coefficient whose degree `d` in a base coordinate has `2 d` above
# `replayDetSize = 8` (`HexCoverings/McCallum.lean`, `primIn`).
REPLAY_DEGREE = 4
BASIS_CASES = 2
MATCHER_CASES = 5
PSC_CASES = 8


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


def terms_of(value, nvars, what):
    require(isinstance(value, list), f"malformed {what}")
    out = []
    for t in value:
        require(isinstance(t, list) and len(t) == 2 and type(t[1]) is int and
                isinstance(t[0], list) and all(type(e) is int and e >= 0 for e in t[0]),
                f"malformed term in {what}")
        require(len(t[0]) == nvars, f"{what}: term in {len(t[0])} variables, not {nvars}")
        out.append((tuple(t[0]), t[1]))
    return out


def canonical(terms, what):
    """A term list in Lean's canonical kernel form (`MvPoly.Kernel.isCanonical`): nonzero
    coefficients and exponent tuples strictly decreasing lexicographically, the first variable
    most significant. Lean compares such lists themselves, so another order of the same terms
    is a different polynomial to it."""
    require(all(c != 0 for _, c in terms), f"a zero coefficient in {what}")
    require(all(a[0] > b[0] for a, b in zip(terms, terms[1:])),
            f"{what} is not in canonical term order")
    return terms


def distinct(xs):
    """The distinct entries in order of first occurrence (`List.eraseDups`)."""
    out = []
    for x in xs:
        if x not in out:
            out.append(x)
    return out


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


def kleene(body, signs):
    """Three-valued truth of the formula from optional atom signs, left to right."""
    it = iter(signs)

    def go(b):
        op = b["op"]
        if op == "atom":
            s = next(it)
            if s is None:
                return None
            return {"eq": s == 0, "ne": s != 0, "lt": s < 0, "le": s <= 0,
                    "gt": s > 0, "ge": s >= 0}[b["cmp"]]
        if op == "true":
            return True
        if op == "false":
            return False
        if op == "not":
            v = go(b["arg"])
            return None if v is None else not v
        left, right = go(b["left"]), go(b["right"])
        if op == "iff":
            return None if left is None or right is None else left == right
        if op == "and":
            if left is False or right is False:
                return False
            return True if left is True and right is True else None
        if left is True or right is True:
            return True
        return False if left is False and right is False else None

    return go(body)


def trim(cs):
    """A coefficient list without trailing zeros."""
    cs = list(cs)
    while cs and cs[-1].is_zero():
        cs.pop()
    return cs


def degree(p):
    """The degree of a coefficient list, `0` for the zero polynomial."""
    return max(len(p) - 1, 0)


def reducta(p):
    """The distinct truncations of a coefficient list below `0, 1, …, deg p + 1`, in that
    order: the zero polynomial first and `p` last."""
    return distinct([trim(p[:i]) for i in range(degree(p) + 2)])


def bareiss(rows, one):
    """The determinant of a square matrix over `ℤ[x₀, …]` by fraction-free (Bareiss)
    elimination with row exchanges, every division exact; `one` for the empty matrix."""
    a = [list(r) for r in rows]
    n = len(a)
    sign, prev = 1, one
    for i in range(n):
        pivot = next((r for r in range(i, n) if not a[r][i].is_zero()), None)
        if pivot is None:
            return 0 * one
        if pivot != i:
            a[i], a[pivot] = a[pivot], a[i]
            sign = -sign
        for r in range(i + 1, n):
            for c in range(i + 1, n):
                q, rem = divmod(a[r][c] * a[i][i] - a[r][i] * a[i][c], prev)
                require(rem.is_zero(), "an inexact Bareiss division")
                a[r][c] = q
        prev = a[i][i]
    return sign * (a[n - 1][n - 1] if n else one)


def primitive(k, f, nonzero):
    """The replay's primitivity check of a member with nonzero coefficients `nonzero` in
    `x₀, …, x_{k-1}`, one base coordinate `x_j` at a time: every coefficient has degree at
    most `REPLAY_DEGREE` in `x_j`, and some coefficient is free of `x_j` or some two have a
    nonzero resultant in `x_j`. Mathematical primitivity alone does not suffice: the
    coefficients `x₀(x₀ - 1), x₀(x₀ - 2), (x₀ - 1)(x₀ - 2)` have no common factor, but each
    two share one."""
    for j in range(k):
        degrees = [c.degrees()[j] for c in nonzero]
        require(max(degrees) <= REPLAY_DEGREE,
                f"a McCallum member {f} of degree {max(degrees)} in x{j} in a coefficient")
        require(0 in degrees or any(
            not a.resultant(b, j).is_zero()
            for i, a in enumerate(nonzero) for b in nonzero[i + 1:]),
            f"a McCallum member {f} without a certified primitivity in x{j}")


class Oracle:
    """Exact evaluation for one certificate, owning one `qqbar` context."""

    def __init__(self, flint, q):
        self.flint = flint
        self.q = q
        self.zero = q.number(0)
        self.points = {}
        self.counts = {}
        self.ctxs = {}

    # Polynomials over ℤ in `v` variables.

    def ctx(self, v):
        if v not in self.ctxs:
            self.ctxs[v] = self.flint.fmpz_mpoly_ctx.get(tuple(f"x{i}" for i in range(v)), "lex")
        return self.ctxs[v]

    def mpoly(self, terms, v):
        """A term list in at most `v` variables, padded to `v`."""
        out = {}
        for e, c in terms:
            require(all(x == 0 for x in e[v:]), "term above the level")
            key = tuple(e[:v]) + (0,) * (v - len(e[:v]))
            out[key] = out.get(key, 0) + c
        return self.ctx(v).from_dict({e: c for e, c in out.items() if c != 0})

    def coefficients(self, f, k):
        """The coefficients of `f ∈ ℤ[x₀, …, x_k]` in `x_k`, constant first, in `k` variables."""
        buckets = {}
        for e, c in f.to_dict().items():
            buckets.setdefault(e[k], {})[e[:k]] = c
        deg = max(buckets, default=-1)
        return [self.ctx(k).from_dict(buckets.get(d, {})) for d in range(deg + 1)]

    def drop_last(self, r, k):
        """A polynomial of `k + 1` variables free of `x_k`, in `k` variables."""
        out = {}
        for e, c in r.to_dict().items():
            require(e[k] == 0, "resultant depends on the eliminated variable")
            out[e[:k]] = c
        return self.ctx(k).from_dict(out)

    # Samples and exact values.

    def point(self, p, length):
        """The exact coordinates of a point's sample, of the given length."""
        s = p["sample"]
        key = json.dumps(s, sort_keys=True)
        if key not in self.points:
            q, flint = self.q, self.flint
            m = ints(s["m"], "defining polynomial")
            require(len(m) >= 2 and m[-1] != 0, "constant defining polynomial")
            mz = flint.fmpz_poly(m)
            require(flint.fmpz_poly.gcd(mz, mz.derivative()).degree() == 0,
                    "defining polynomial is not squarefree")
            lo, hi = rat(s["lo"]), rat(s["hi"])
            require(lo < hi, "empty isolating interval")
            require(all(e.denominator & (e.denominator - 1) == 0 for e in (lo, hi)),
                    "an isolating interval with an endpoint that is not dyadic")
            require(all(sum(c * e ** i for i, c in enumerate(m)) != 0 for e in (lo, hi)),
                    "a root of m at an endpoint of the isolating interval")
            qlo, qhi = q.number(lo), q.number(hi)
            inside = isolated(q, m, qlo, qhi)
            require(len(inside) == 1, f"interval holds {len(inside)} roots of m, not one")
            coords, nums = [], []
            for c in s["coords"]:
                num, den = ints(c["num"], "coordinate"), c["den"]
                require(type(den) is int and den > 0, "nonpositive denominator")
                coords.append(flint.fmpq_poly(num) / den)
                nums.append(num)
            require(not rational(flint, q, m, qlo, qhi, nums) or len(m) == 2,
                    "a rational tuple whose defining polynomial is not of degree one")
            self.points[key] = (inside[0], flint.fmpq_poly(m), coords)
        theta, m, coords = self.points[key]
        require(len(coords) == length, f"sample of length {len(coords)}, not {length}")
        return key, theta, m, coords

    def at_theta(self, r, theta):
        """`r(θ)` for `r ∈ ℚ[t]`, by Horner in `qqbar`."""
        q = self.q
        value = self.zero
        for c in reversed(r.coeffs()):
            value = q.binary("add", q.binary("mul", value, theta), q.number(str(c)))
        return value

    def residues(self, terms, coords, m, upto):
        """The coefficients of a polynomial in `x_upto` after substituting the first `upto`
        coordinates, each reduced modulo `m` in `ℚ[t]`."""
        flint = self.flint
        out = {}
        powers = {}
        for e, c in terms:
            t = flint.fmpq_poly([c])
            for i in range(upto):
                if e[i]:
                    if (i, e[i]) not in powers:
                        powers[(i, e[i])] = (coords[i] ** e[i]) % m
                    t = (t * powers[(i, e[i])]) % m
            d = e[upto] if upto < len(e) else 0
            require(all(x == 0 for x in e[upto + 1:]), "term above the level")
            out[d] = (out.get(d, flint.fmpq_poly([0])) + t) % m
        return out

    def count(self, p, j, terms, need=True):
        """`(zero, total, below, isRoot)` of a level-`j` polynomial at a point. With `need`,
        the count must be among those Lean emitted for the point; without, a count Lean did
        not emit is `None`."""
        emitted = p.get("counts")
        require(isinstance(emitted, list), "a point whose facts Lean rejected")
        # Lean's `lookup` compares the term lists themselves, so the key must match in order.
        if not any(c["level"] == j and terms_of(c["poly"], j, "counted polynomial") == terms
                   for c in emitted):
            require(not need, f"no root-count evidence for a level-{j} polynomial at a point")
            return None
        return self.exact_count(p, j, terms)

    def exact_count(self, p, j, terms):
        """`(zero, total, below, isRoot)` of a level-`j` polynomial at a point, by FLINT."""
        key, theta, m, coords = self.point(p, len(p["sample"]["coords"]))
        require(1 <= j <= len(coords), f"count of level {j} at a sample of length {len(coords)}")
        ck = (key, j, json.dumps(sorted(terms)))
        if ck not in self.counts:
            q = self.q
            res = self.residues(terms, coords, m, j - 1)
            deg = max(res, default=-1)
            values = [self.at_theta(res.get(d, self.flint.fmpq_poly([0])), theta)
                      for d in range(deg + 1)]
            while values and q.compare(values[-1], self.zero) == 0:
                values.pop()
            if not values:
                self.counts[ck] = (True, 0, 0, False)
            else:
                b = self.at_theta(coords[j - 1], theta)
                roots = [r for r, _ in q.roots(values)] if len(values) > 1 else []
                below = sum(1 for r in roots if q.compare(r, b) < 0)
                is_root = any(q.compare(r, b) == 0 for r in roots)
                self.counts[ck] = (False, len(roots), below, is_root)
        return self.counts[ck]

    def sign(self, p, terms, v):
        """The sign of a polynomial of level at most `v` at a point of length `v`."""
        key, theta, m, coords = self.point(p, v)
        res = self.residues(terms, coords, m, v)
        require(set(res) <= {0}, "atom above the point's level")
        value = self.at_theta(res.get(0, self.flint.fmpq_poly([0])), theta)
        c = self.q.compare(value, self.zero)
        return (c > 0) - (c < 0)

    def lean_counts(self, p):
        """Every count Lean emitted for a point equals the oracle's."""
        counts = p.get("counts")
        require(isinstance(counts, list), "a point whose facts Lean rejected")
        for c in counts:
            j = c["level"]
            terms = terms_of(c["poly"], j, "counted polynomial")
            ours = self.exact_count(p, j, terms)
            theirs = (c["zero"], c["total"], c["below"], c["isRoot"])
            require(ours == theirs, f"counts of {c['poly']} at level {j}: Lean {theirs}, "
                    f"FLINT {ours}")


class Checker:
    """The semantic checks of one refutation certificate."""

    def __init__(self, oracle, n, body, operator):
        self.o = oracle
        self.n = n
        self.body = body
        self.atoms = [canonical(terms_of(a, n, "atom"), "atom") for a in atoms(body)]
        require(operator in ("mcCallum", "collins"), f"unknown operator {operator}")
        self.operator = operator
        # Collins' projection members that only a required pair contributes, as (the child
        # indices down to the covering, the member's position).
        self.pair_only = []

    # Cells over root indices of a level's family, at a point.

    def is_root_of(self, p, j, f, a):
        zero, _, below, is_root = self.o.count(p, j, f)
        return not zero and is_root and below == a

    def above(self, p, j, f, a):
        """The root of index `a` of `f` lies strictly below the coordinate."""
        zero, _, below, _ = self.o.count(p, j, f)
        return not zero and a < below

    def under(self, p, j, f, a):
        """The root of index `a` of `f` lies strictly above the coordinate."""
        zero, total, below, is_root = self.o.count(p, j, f)
        return not zero and a < total and below + int(is_root) <= a

    def mem(self, p, j, level):
        fam, cell = level["family"], level["cell"]
        if cell[0] == "root":
            return self.is_root_of(p, j, fam[cell[1]], cell[2])
        lo, hi = cell[1], cell[2]
        return ((lo is None or self.above(p, j, fam[lo[0]], lo[1])) and
                (hi is None or self.under(p, j, fam[hi[0]], hi[1])))

    def in_path(self, p, path):
        return all(self.mem(p, j + 1, level) for j, level in enumerate(path))

    # Product identities over the path.

    def product(self, path, v, pr):
        """`d · ∏ gᵢ^{eᵢ}` and `c` of a product identity, in `v` variables."""
        require(type(pr["c"]) is int and type(pr["d"]) is int and pr["c"] != 0 and pr["d"] != 0,
                "a zero scale in a product identity")
        P = self.o.ctx(v).from_dict({(0,) * v: pr["d"]})
        for j, i, e in pr["factors"]:
            require(1 <= j <= len(path), f"factor of level {j} outside the path")
            level = path[j - 1]
            require(i in level["members"], f"factor {i} of level {j} is not a subfamily member")
            P = P * self.o.mpoly(level["family"][i], v) ** e
        return pr["c"], P

    # McCallum's projection of a required family.

    def mc_projection(self, k, fs):
        """McCallum's projection of `fs ⊆ ℤ[x₀, …, x_k]`, in `k` variables, after its basis
        checks: the nonzero coefficients of each member, constant first, then `Res(f, ∂f)` for
        each member of degree at least two and `Res(f, g)` for the pair."""
        coefficients, resultants = [], []
        for f in fs:
            cs = self.o.coefficients(f, k)
            require(len(cs) >= 2, "a McCallum member of degree zero in its main variable")
            nonzero = [c for c in cs if not c.is_zero()]
            primitive(k, f, nonzero)
            coefficients.extend(nonzero)
        for f in fs:
            if len(self.o.coefficients(f, k)) >= 3:
                r = f.resultant(f.derivative(k), k)
                require(not r.is_zero(), f"a McCallum member {f} that is not squarefree")
                resultants.append(self.o.drop_last(r, k))
        if len(fs) == 2:
            r = fs[0].resultant(fs[1], k)
            require(not r.is_zero(), "a McCallum pair with a common factor")
            resultants.append(self.o.drop_last(r, k))
        return distinct(coefficients + resultants)

    # Collins' projection of a required family.

    def univariate(self, f, k):
        """`f ∈ ℤ[x₀, …, x_k]` as its coefficient list in `x_k`, constant first, without
        trailing zeros (the zero polynomial is `[]`)."""
        return trim(self.o.coefficients(f, k))

    def psc(self, k, f, g, j):
        """The principal subresultant coefficient of index `j` of `f, g` at their degrees
        `m, n` (`0` for the zero polynomial), `j ≤ min(m, n)`: the determinant of the
        `(m + n - 2j)`-square matrix whose rows are the coefficients of
        `x^{n-j-1} f, …, f, x^{m-j-1} g, …, g` at the degrees `m + n - j - 1, …, j`, read
        from coefficient lists, so an index below zero or above the degree reads zero.
        The empty matrix (`j = m = n`) has determinant `1`."""
        m, n = degree(f), degree(g)
        zero = self.o.ctx(k).from_dict({})
        at = lambda p, i: p[i] if 0 <= i < len(p) else zero
        top = m + n - j - 1
        rows = [[at(f, top - c - (n - j - 1 - a)) for c in range(m + n - 2 * j)]
                for a in range(n - j)]
        rows += [[at(g, top - c - (m - j - 1 - b)) for c in range(m + n - 2 * j)]
                 for b in range(m - j)]
        return bareiss(rows, self.o.ctx(k).from_dict({(0,) * k: 1}))

    def pscs(self, k, f, g):
        """The principal subresultant coefficients of `f, g` at every index from `0` through
        the smaller degree."""
        return [self.psc(k, f, g, j) for j in range(min(degree(f), degree(g)) + 1)]

    def collins_projection(self, k, f):
        """Collins' projection of `{f}`, `f ∈ ℤ[x₀, …, x_k]`, in `k` variables, before zero
        members are dropped: with `T` the distinct reducta of `f` in `x_k` (its truncations
        below `0, 1, …, deg f + 1`), the coefficients `r_0, …, r_{deg r}` of every `r ∈ T`,
        then the principal subresultant coefficients of every `r` with `∂r/∂x_k`, then those
        of `T[i], T[j]` for every `i ≤ j`, in that order."""
        T = reducta(self.univariate(f, k))
        out = []
        zero = self.o.ctx(k).from_dict({})
        for r in T:
            out += [r[i] if i < len(r) else zero for i in range(degree(r) + 1)]
        for r in T:
            out += self.pscs(k, r, trim([i * c for i, c in enumerate(r)][1:]))
        for i, r in enumerate(T):
            for s in T[i:]:
                out += self.pscs(k, r, s)
        return out

    def cross(self, k, f, g):
        """The principal subresultant coefficients of every reductum of `f` with every
        reductum of `g`, `f` first, in `k` variables, before zero members are dropped."""
        tf, tg = reducta(self.univariate(f, k)), reducta(self.univariate(g, k))
        return [p for r in tf for s in tg for p in self.pscs(k, r, s)]

    def collins_required(self, k, polys, fams):
        """The distinct nonzero members of the Collins projections of the required families:
        Collins' projection of each singleton and the reductum pairs (`cross`) of each pair,
        the distinct nonzero members of each family in its order, then the distinct ones over
        all families in order. Also the positions of the members no singleton contributes."""
        out, singles = [], []
        for F in fams:
            ps = (self.collins_projection(k, polys[F[0]]) if len(F) == 1
                  else self.cross(k, polys[F[0]], polys[F[1]]))
            ps = distinct([p for p in ps if not p.is_zero()])
            out += ps
            if len(F) == 1:
                singles += ps
        out = distinct(out)
        return out, [i for i, r in enumerate(out) if r not in singles]

    # The covering.

    def required(self, k, fam, chain, children):
        """The required families, singletons `(q,)` and pairs `(q, d)` with `q < d`, by the
        SPEC's rule and in its order. A count Lean did not emit counts as a root."""
        defs = [b["member"] for b in chain]

        def has_below(q, i):
            c = self.o.count(chain[i]["point"], k + 1, fam[q], need=False)
            return c is None or (not c[0] and c[2] + int(c[3]) > 0)

        def has_above(q, i):
            c = self.o.count(chain[i]["point"], k + 1, fam[q], need=False)
            return c is None or (not c[0] and c[2] < c[1])

        singles = distinct([q for c in children for q in c["members"]] + defs)
        within = []
        for c in children:
            cell = c["cell"]
            for q in c["members"]:
                if "section" in cell:
                    i = cell["section"]
                    bounds = [i] if has_below(q, i) or has_above(q, i) else []
                else:
                    bounds = ([cell["lo"]] if cell["lo"] is not None and has_below(q, cell["lo"])
                              else []) + \
                             ([cell["hi"]] if cell["hi"] is not None and has_above(q, cell["hi"])
                              else [])
                within += [tuple(sorted((q, defs[i]))) for i in bounds if defs[i] != q]
        chained = [tuple(sorted((a, b))) for a, b in zip(defs, defs[1:]) if a != b]
        return [(q,) for q in singles] + distinct(within + chained)

    def cover(self, path, k, cov, where=()):
        require(len(path) == k, "path length")
        o = self.o
        raw = cov["family"]
        fam = [terms_of(f, k + 1, "family member") for f in raw]
        polys = [o.mpoly(f, k + 1) for f in fam]
        chain, children, assign = cov["chain"], cov["children"], cov["assign"]
        # Chain points: the stated root of the defining polynomial, in the path, increasing.
        for b in chain:
            p = b["point"]
            o.point(p, k + 1)
            o.lean_counts(p)
            require(0 <= b["member"] < len(fam), "chain member outside the family")
            require(self.in_path(p, path), "a chain point outside the base cell")
            require(self.is_root_of(p, k + 1, fam[b["member"]], b["index"]),
                    f"chain point is not root {b['index']} of member {b['member']}")
        for b, b2 in zip(chain, chain[1:]):
            require(self.above(b2["point"], k + 1, fam[b["member"]], b["index"]),
                    "chain points out of order")
        # Children: resolved cells, points in their cells, empty sectors.
        resolved = []
        for ci, c in enumerate(children):
            cell, members, p = c["cell"], c["members"], c["point"]
            require(all(type(g) is int and 0 <= g < len(fam) for g in members),
                    "subfamily member outside the family")
            if "section" in cell:
                i = cell["section"]
                require(0 <= i < len(chain), "section outside the chain")
                rc = ("root", chain[i]["member"], chain[i]["index"])
            else:
                lo, hi = cell["lo"], cell["hi"]
                require(all(x is None or 0 <= x < len(chain) for x in (lo, hi)),
                        "sector bound outside the chain")
                require(lo is None or hi is None or lo < hi, "empty sector")
                at = lambda x: None if x is None else (chain[x]["member"], chain[x]["index"])
                rc = ("sector", at(lo), at(hi))
            resolved.append(rc)
            o.point(p, k + 1)
            o.lean_counts(p)
            level = {"cell": rc, "family": fam, "members": members}
            require(self.in_path(p, path), "a child point outside the base cell")
            require(self.mem(p, k + 1, level), "a child point outside its cell")
            for g in members:
                if self.operator == "mcCallum":
                    require(not o.count(p, k + 1, fam[g])[0],
                            f"member {g} vanishes at a child point (McCallum)")
                if "section" in cell:
                    continue
                lo, hi = cell["lo"], cell["hi"]
                cnt = lambda x: o.count(chain[x]["point"], k + 1, fam[g])
                if lo is None and hi is None:
                    zero, total, _, _ = o.count(p, k + 1, fam[g])
                    empty = zero or total == 0
                elif lo is None:
                    h = cnt(hi)
                    empty = h[0] or h[2] == 0
                elif hi is None:
                    lc = cnt(lo)
                    empty = lc[0] or lc[1] == lc[2] + int(lc[3])
                else:
                    lc, h = cnt(lo), cnt(hi)
                    empty = lc[0] or h[0] or h[2] == lc[2] + int(lc[3])
                require(empty, f"member {g} has a root inside a sector")
            path2 = path + [level]
            if "cover" in c:
                require(k + 2 <= self.n, "a covering above the formula's arity")
                self.cover(path2, k + 1, c["cover"], where + (ci,))
            else:
                self.conflict(path2, k + 1, p, c["atoms"])
        # The assignment covers every chain cell.
        require(len(assign) == 2 * len(chain) + 1, "assignment length")
        for i, ci in enumerate(assign):
            require(type(ci) is int and 0 <= ci < len(children), "assignment outside the children")
            cell = children[ci]["cell"]
            if "section" in cell:
                ok = i == 2 * cell["section"] + 1
            else:
                ok = ((cell["lo"] is None or 2 * cell["lo"] + 1 < i) and
                      (cell["hi"] is None or i < 2 * cell["hi"] + 1))
            require(ok, f"chain cell {i} is not in its assigned child")
        # The operator's projection of the required families, with product identities above
        # x₀, one to one and in order. McCallum's must accept every required family at every
        # level; Collins' is unchecked over ℝ⁰ and refuses none.
        if self.operator == "mcCallum":
            members = distinct([r for F in self.required(k, fam, chain, children)
                                for r in self.mc_projection(k, [polys[i] for i in F])])
            what = "McCallum"
        elif k > 0:
            members, pair_only = self.collins_required(k, polys,
                                                       self.required(k, fam, chain, children))
            self.pair_only += [(where, i) for i in pair_only]
            what = "Collins"
        if k > 0:
            req = cov["req"]
            require(len(req) == len(members),
                    f"{len(req)} product identities for {len(members)} {what} projection members")
            for r, pr in zip(members, req):
                c, P = self.product(path, k, pr)
                require(c * r == P,
                        f"{what} projection member {r} does not satisfy its product identity")

    def conflict(self, path, v, p, known):
        require(isinstance(known, list) and len(known) == len(self.atoms),
                "one atom entry per atom")
        signs = []
        for f, w in zip(self.atoms, known):
            if w is None:
                signs.append(None)
                continue
            require(all(all(x == 0 for x in e[v:]) for e, _ in f), "atom above the conflict level")
            s = self.o.sign(p, [(e[:v], c) for e, c in f], v)
            require(w["sign"] == s, f"atom sign {w['sign']} at the conflict, FLINT {s}")
            if f:
                c, P = self.product(path, self.n, w["factors"])
                require(c * self.o.mpoly(f, self.n) == P, "atom factorization does not hold")
            signs.append(s)
        require(kleene(self.body, signs) is False, "the atom signs do not falsify the formula")


def check_record(flint, QQBar, record):
    require(record.get("schema") == "hex-coverings" and record.get("version") == 1 and
            record.get("kind") == "refutation", "foreign schema")
    require(record.get("checked") is True, "Lean's checker rejects its own export")
    n = record["arity"]
    with QQBar() as q:
        checker = Checker(Oracle(flint, q), n, record["body"], record["operator"])
        if n == 0:
            signs = [(lambda s: (s > 0) - (s < 0))(sum(c for _, c in f)) for f in checker.atoms]
            require(kleene(record["body"], signs) is False, "a closed formula that holds")
        else:
            checker.cover([], 0, record["cover"])
        return checker.pair_only


def mutations(record):
    """Corruptions of a certificate, each of which the oracle must reject; a mutation aimed at
    one sample check also names the rejection it must meet (a substring of the message)."""
    def first(cov, key):
        return next(c for c in cov["children"] if key in c)

    def nested(rec):
        return first(rec["cover"], "cover")["cover"]

    out = []
    r = copy.deepcopy(record)
    leaf = first(nested(r), "atoms")
    w = next(a for a in leaf["atoms"] if a is not None)
    w["sign"] = -w["sign"] if w["sign"] != 0 else 1
    out.append(("flipped atom sign", r, None))
    r = copy.deepcopy(record)
    r["cover"]["chain"][0]["index"] += 1
    out.append(("shifted root index", r, None))
    r = copy.deepcopy(record)
    sub = nested(r)
    sub["req"] = [dict(p, c=2 * p["c"]) for p in sub["req"]]
    out.append(("scaled product identities", r, None))
    r = copy.deepcopy(record)
    r["cover"]["assign"] = [0] * len(r["cover"]["assign"])
    out.append(("one child assigned every chain cell", r, None))
    r = copy.deepcopy(record)
    coords = r["cover"]["chain"][0]["point"]["sample"]["coords"]
    coords[-1]["num"] = [c + 1000 * coords[-1]["den"] if i == 0 else c
                         for i, c in enumerate(coords[-1]["num"] or [0])]
    out.append(("chain point moved off its root", r, None))
    r = copy.deepcopy(record)
    r["cover"]["chain"][0]["point"]["counts"] = []
    out.append(("chain point without its counts", r, None))
    r = copy.deepcopy(record)
    key = next(c for c in nested(r)["chain"][0]["point"]["counts"] if len(c["poly"]) > 1)
    key["poly"].reverse()
    out.append(("count keyed by its terms in another order", r, None))
    r = copy.deepcopy(record)
    r["cover"]["chain"][0]["point"]["sample"]["lo"] = [-1, 3]
    out.append(("non-dyadic interval endpoint", r, "not dyadic"))
    r = copy.deepcopy(record)
    r["cover"]["chain"][0]["point"]["sample"]["m"] = [0, -1, 1]
    out.append(("defining polynomial with a root at an endpoint", r, "a root of m at an endpoint"))
    for what, num in (("rational tuple with a defining polynomial of degree two", []),
                      ("rational tuple written t/1 with a defining polynomial of degree two",
                       [0, 1])):
        r = copy.deepcopy(record)
        sample = r["cover"]["chain"][0]["point"]["sample"]
        sample["m"] = [0, -2, 1]
        sample["coords"][0]["num"] = num
        out.append((what, r, "not of degree one"))
    r = copy.deepcopy(record)
    r["body"]["terms"].reverse()
    out.append(("formula atom with its terms in another order", r, None))
    r = copy.deepcopy(record)
    sub = nested(r)
    sub["req"][0]["c"] = -sub["req"][0]["c"]
    out.append(("negated product identity", r, None))
    r = copy.deepcopy(record)
    sub = nested(r)
    sub["req"] = sub["req"][:-1]
    out.append(("dropped product identity", r, None))
    return out


def collins_mutations(record, relabelled, pair_only, line):
    """Corruptions of the projection identities of a Collins certificate, at its last
    covering above `x₀` with at least two, each with the message of the check it must fail:
    the first identity's scale doubled, the last two exchanged and the last dropped, and the
    operator relabelled McCallum's, which must fail with `relabelled`. With `pair_only` (the
    members only a required pair contributes, `Checker.pair_only`), also the first such
    member's identity scale doubled. With `line`, also the count of a member at the point of
    a child sector unbounded on both sides removed, which Collins' sector check reads."""
    def covers(cov, k):
        yield k, cov
        for c in cov["children"]:
            if "cover" in c:
                yield from covers(c["cover"], k + 1)

    def target(rec):
        return [cov for k, cov in covers(rec["cover"], 0) if k > 0 and len(cov["req"]) >= 2][-1]

    identity = "does not satisfy its product identity"
    out = []
    r = copy.deepcopy(record)
    target(r)["req"][0]["c"] *= 2
    out.append(("doubled Collins identity scale", r, identity))
    r = copy.deepcopy(record)
    req = target(r)["req"]
    req[-2], req[-1] = req[-1], req[-2]
    out.append(("exchanged Collins identities", r, identity))
    r = copy.deepcopy(record)
    target(r)["req"].pop()
    out.append(("dropped Collins identity", r, "product identities for"))
    if pair_only:
        r = copy.deepcopy(record)
        where, i = pair_only[0]
        cov = r["cover"]
        for ci in where:
            cov = cov["children"][ci]["cover"]
        cov["req"][i]["c"] *= 2
        out.append(("doubled scale of a pair-only Collins identity", r, identity))
    if line:
        r = copy.deepcopy(record)
        k, cov, c = next((k, cov, c) for k, cov in covers(r["cover"], 0) for c in cov["children"]
                         if "lo" in c["cell"] and c["cell"]["lo"] is None and
                         c["cell"]["hi"] is None and c["members"])
        poly = cov["family"][c["members"][0]]
        counts = c["point"]["counts"]
        kept = [e for e in counts if not (e["level"] == k + 1 and e["poly"] == poly)]
        require(len(kept) < len(counts), "no count to remove at an unbounded sector")
        c["point"]["counts"] = kept
        out.append(("member count removed at an unbounded sector", r,
                    f"no root-count evidence for a level-{k + 1} polynomial"))
    r = copy.deepcopy(record)
    r["operator"] = "mcCallum"
    out.append(("Collins certificate relabelled McCallum's", r, relabelled))
    return out


def match_streams(search, exported):
    """The disagreements between the `unsat` records of the search stream and the exported
    refutations, keyed by case: a duplicate case, a case in one stream only, or a different
    arity, formula or operator."""
    problems, seen, refuted = [], set(), {}
    for r in search:
        if r["case"] in seen:
            problems.append(f"{r['case']}: duplicate case in the search stream")
        seen.add(r["case"])
        if r.get("verdict") == "unsat":
            refuted[r["case"]] = (r["arity"], r["body"], r["refutationOperator"])
    for case in sorted(set(refuted) | set(exported)):
        if refuted.get(case) != exported.get(case):
            problems.append(f"{case}: the search stream's unsat record and the refutation "
                            "stream disagree (case, arity, formula or operator)")
    return problems


def matcher_cases():
    """Stream mismatches that `match_streams` must detect: a refutation missing, an extra
    one, a different formula, a duplicate search record, and a duplicate with another
    verdict."""
    body = {"op": "atom", "cmp": "lt", "terms": [[[2], 1]]}
    search = [{"case": "a", "verdict": "unsat", "arity": 1, "body": body,
               "refutationOperator": "mcCallum"}]
    exported = {"a": (1, body, "mcCallum")}
    require(not match_streams(search, exported), "the stream matcher rejects matching streams")
    other = {"op": "atom", "cmp": "gt", "terms": [[[2], 1]]}
    cases = [(search, {}), (search, dict(exported, b=(1, body, "mcCallum"))),
             (search, {"a": (1, other, "mcCallum")}), (search + search, exported),
             (search + [dict(search[0], verdict="sat")], exported)]
    return sum(1 for s, e in cases if match_streams(s, e))


def basis_cases(flint):
    """Members that are primitive but that the replay's basis check refuses, each of which
    `primitive` must reject: coefficients `x₀(x₀ - 1), x₀(x₀ - 2), (x₀ - 1)(x₀ - 2)` with no
    common factor but a common factor in every pair, and the coefficients `x₀⁵ + 1, 1` above
    the degree bound. The member `x₀ x₁ + 1`, with a constant coefficient, passes."""
    ctx = flint.fmpz_mpoly_ctx.get(("x0",), "lex")
    x0 = ctx.gens()[0]
    rejected = 0
    for nonzero in ([x0 * (x0 - 1), x0 * (x0 - 2), (x0 - 1) * (x0 - 2)], [x0 ** 5 + 1, 1 + 0 * x0]):
        try:
            primitive(1, "basis case", nonzero)
        except OracleMismatch:
            rejected += 1
    primitive(1, "basis case", [1 + 0 * x0, x0])
    return rejected


def psc_cases(flint, QQBar):
    """Principal subresultant coefficients over `x₀` of `f = x₁² + x₀ x₁ + x₀ - 1`, worked by
    hand: with `∂f = 2 x₁ + x₀`, index `0` is `Res(f, ∂f) = -x₀² + 4 x₀ - 4` and index `1` the
    leading coefficient `2` of `∂f`; with `x₁ - x₀`, index `0` is `Res = 2 x₀² + x₀ - 1`, also
    FLINT's resultant; `f` with itself has `0, 0, 1`. The reductum pairs (`cross`), distinct
    and nonzero, in order: of `x₁ - x₀` and `x₁ + x₀` (reducta `0, ∓x₀, x₁ ∓ x₀`), the empty
    determinant `1`, `-x₀` and `x₀` from a constant reductum with a linear one, and the
    resultant `2 x₀` (a zero reductum with a linear one gives `0`); of `x₀` and `x₁² - x₀`,
    `1` and the determinant `x₀²` of `x₀` with `x₁² - x₀`; of `x₁² - x₀` with itself, `1` and
    `x₀²` from its constant reductum `-x₀` with it, its equal reducta vanishing below the
    degree. The required projection of `{f}, {g}, {f, g}` for `f = x₁² + x₁ + x₀` and
    `g = x₁² - x₁ + x₀ + 1` has the pair-only member `2 x₀ + 1`, the resultant of the linear
    reducta `x₁ + x₀` and `-x₁ + x₀ + 1` (the determinant of `[[1, x₀], [-1, x₀ + 1]]`), which
    no singleton contributes. Returns how many agree."""
    with QQBar() as q:
        checker = Checker(Oracle(flint, q), 2, {"op": "true"}, "collins")
        o = checker.o
        x0, x1 = o.ctx(2).gens()
        f, g = x1 ** 2 + x0 * x1 + x0 - 1, x1 - x0
        y = o.ctx(1).gens()[0]
        uf, ug = checker.univariate(f, 1), checker.univariate(g, 1)
        ud = trim([i * c for i, c in enumerate(uf)][1:])
        cases = [(checker.pscs(1, uf, ud), [-y ** 2 + 4 * y - 4, 2 + 0 * y]),
                 (checker.pscs(1, uf, ug), [2 * y ** 2 + y - 1, 1 + 0 * y]),
                 ([checker.psc(1, uf, ug, 0)], [o.drop_last(f.resultant(g, 1), 1)]),
                 (checker.pscs(1, uf, uf), [0 * y, 0 * y, 1 + 0 * y])]
        p = x1 ** 2 - x0
        for f, g, expected in [(x1 - x0, x1 + x0, [1 + 0 * y, -y, y, 2 * y]),
                               (x0 + 0 * x1, p, [1 + 0 * y, y ** 2]),
                               (p, p, [1 + 0 * y, y ** 2])]:
            cases.append((distinct([r for r in checker.cross(1, f, g) if not r.is_zero()]),
                          expected))
        members, pair_only = checker.collins_required(
            1, [x1 ** 2 + x1 + x0, x1 ** 2 - x1 + x0 + 1], [(0,), (1,), (0, 1)])
        cases.append(([members[i] for i in pair_only if members[i] == 2 * y + 1], [2 * y + 1]))
        return sum(1 for ours, expected in cases if ours == expected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--profile", default="ci")
    parser.add_argument("--seed", type=int, default=20261211)
    parser.add_argument("--failure-dir", type=Path, default=ROOT / "conformance-failures")
    parser.add_argument("--search", type=Path, default=SEARCH,
                        help="the search stream whose unsat records the refutations must match")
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
    seen, checked, failures, mutated, collins_mutated = set(), set(), 0, 0, 0
    exported = {}
    errors = (OracleMismatch, KeyError, TypeError, ValueError, IndexError, ArithmeticError,
              StopIteration)
    try:
        for line in stream:
            record = json.loads(line)
            case = record.get("case")
            try:
                require(isinstance(case, str) and case not in seen, "duplicate or missing case")
                seen.add(case)
                exported[case] = (record.get("arity"), record.get("body"), record.get("operator"))
                pair_only = check_record(flint, QQBar, record)
                # The fallback cases must export Collins' projection and the other required
                # cases McCallum's; any other case may export either.
                if case in REQUIRED:
                    require(record["operator"] == ("collins" if case in COLLINS else "mcCallum"),
                            f"{case} exports operator {record['operator']}")
                if case in COLLINS and COLLINS[case][1]:
                    require(pair_only, f"{case} has no projection member that only a pair "
                            "contributes")
                checked.add(case)
                cases = (mutations(record) if case == MUTATED else
                         collins_mutations(record, COLLINS[case][0],
                                           pair_only if COLLINS[case][1] else [],
                                           COLLINS[case][2])
                         if case in COLLINS else [])
                for what, bad, expect in cases:
                    try:
                        check_record(flint, QQBar, bad)
                    except errors as exc:
                        if expect is not None and expect not in str(exc):
                            raise OracleMismatch(
                                f"a certificate with a {what} is rejected for another "
                                f"reason: {exc}") from exc
                        if case == MUTATED:
                            mutated += 1
                        else:
                            collins_mutated += 1
                        continue
                    raise OracleMismatch(f"the oracle accepts a certificate with a {what}")
            except Unavailable:
                raise
            except errors as exc:
                failures += 1
                write_failure(args.failure_dir, library="HexCoverings", profile=args.profile,
                              seed=args.seed, case_id=f"{case}-refutation", kind="refutation",
                              input_record=record, lean_output=record.get("checked"),
                              oracle_output=None, oracle_name="python-flint qqbar, fmpz_mpoly",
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
    with args.search.open() as search:
        unmatched = match_streams([json.loads(line) for line in search], exported)
    for problem in unmatched:
        failures += 1
        print(f"FAIL {problem}", file=sys.stderr)
    matcher = matcher_cases()
    if matcher != MATCHER_CASES:
        failures += 1
        print(f"FAIL {matcher} of {MATCHER_CASES} stream mismatches detected", file=sys.stderr)
    psc = psc_cases(flint, QQBar)
    if psc != PSC_CASES:
        failures += 1
        print(f"FAIL {psc} of {PSC_CASES} hand-worked subresultant coefficients agree",
              file=sys.stderr)
    basis = basis_cases(flint)
    if basis != BASIS_CASES:
        failures += 1
        print(f"FAIL {basis} of {BASIS_CASES} basis cases rejected", file=sys.stderr)
    missing = REQUIRED - checked
    if missing:
        failures += 1
        print(f"FAIL missing refutation cases: {sorted(missing)}", file=sys.stderr)
    if mutated != MUTATIONS:
        failures += 1
        print(f"FAIL {mutated} of {MUTATIONS} mutations rejected", file=sys.stderr)
    if collins_mutated != COLLINS_MUTATIONS:
        failures += 1
        print(f"FAIL {collins_mutated} of {COLLINS_MUTATIONS} Collins mutations rejected",
              file=sys.stderr)
    collins = sum(1 for case in checked if exported[case][2] == "collins")
    print(f"HexCoverings: {len(seen)} refutations, {len(checked)} checked ({collins} Collins), "
          f"{mutated} mutations, {collins_mutated} Collins mutations and {basis} basis cases "
          f"rejected, {failures} failures ({VERSION})")
    return int(failures != 0)


if __name__ == "__main__":
    raise SystemExit(main())
