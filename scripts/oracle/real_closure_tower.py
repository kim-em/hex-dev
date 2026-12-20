#!/usr/bin/env python3
"""Independent Z3 RCF check of the algebraic five-stage tower over Q(eps).

Builds the stages of `bench/HexRealClosure/TowerMeasurements.lean` with the
Z3 RCF API: one positive infinitesimal, then the least real root of each
stage polynomial, found by sorting the roots `MkRoots` returns with exact
comparisons. For every stage it reports the number of distinct real
roots and the sign of the least root. Given the functional JSONL emitted by
`hexrealclosure_tower functional ARM STAGES`, it checks that every emitted
stage agrees on these two values and that the emitted equation sign is zero.
Elapsed Z3 times are context only, not a comparator target.
"""
from __future__ import annotations

import argparse
import json
import math
from pathlib import Path
import sys
import time
import functools
from fractions import Fraction

from z3 import z3rcf


def stages():
    """Yield (name, least root, roots, elapsed ns, coefficients) for r0..r4."""
    ctx = z3rcf.RCFContext() if hasattr(z3rcf, 'RCFContext') else None
    e = z3rcf.MkInfinitesimal(ctx) if ctx is not None else z3rcf.MkInfinitesimal()

    def roots(coefficients):
        # MkRoots need not return infinitesimally close roots in increasing
        # order (at r0 it lists eps - sqrt 2 before -sqrt 2), so sort exactly.
        began = time.monotonic_ns()
        found = z3rcf.MkRoots(coefficients, ctx) if ctx is not None else z3rcf.MkRoots(coefficients)
        elapsed = time.monotonic_ns() - began
        order = functools.cmp_to_key(lambda a, b: -1 if a < b else (1 if b < a else 0))
        return sorted(found, key=order), elapsed

    one = e - e + 1
    # Ascending coefficient lists, matching TowerMeasurements.lean.
    c0 = [4 - 2 * e * e, 4 * e, e * e - 4, -2 * e, one]
    r0s, t = roots(c0)
    r0 = r0s[0]
    yield 'r0', r0, r0s, t, c0
    c1 = [(16 - 20 * e**2 + 8 * e**4 - e**6) * r0 - 8 * e**5 + 32 * e**3 - 32 * e,
          0 * one, 2 * e**4 - 8 * e**2 + 8]
    r1s, t = roots(c1)
    r1 = r1s[0]
    yield 'r1', r1, r1s, t, c1
    c2 = [-one, 0 * one, r1, 3 * one, one]
    r2s, t = roots(c2)
    r2 = r2s[0]
    yield 'r2', r2, r2s, t, c2
    c3 = [-3 * one, 0 * one, 3 * r2, r1, 0 * one, one]
    r3s, t = roots(c3)
    r3 = r3s[0]
    yield 'r3', r3, r3s, t, c3
    c4 = [-7 * one, one, 2 * one, 0 * one, r3, 8 * one]
    r4s, t = roots(c4)
    yield 'r4', r4s[0], r4s, t, c4


def constant(level, data):
    """Rational value of a Hex encoding that is a constant, else None.

    Level 0 is a base `Q(eps)` fraction `[1, numerator, denominator]` whose
    parts list rational literals `[0, n, d]` by degree; level k is `[]` (zero) or
    `[coefficients, sign]` over level k-1.
    """
    if level == 0:
        # Only the fraction syntax `[1, numerator, denominator]` occurs over Q(eps).
        if type(data) is not list or len(data) != 3 or data[0] != 1 or type(data[0]) is not int:
            return None
        # Numerator and denominator list coefficients by degree in eps; each
        # coefficient is a rational literal `[0, n, d]`. A constant has one each.
        _, num, den = data
        if type(num) is not list or type(den) is not list or len(den) != 1:
            return None
        if num == []:
            # Zero: `[1, [], [[0, 1, 1]]]`.
            one = den[0]
            ok = type(one) is list and len(one) == 3 and all(type(x) is int for x in one) \
                and one == [0, 1, 1]
            return Fraction(0) if ok else None
        if len(num) != 1:
            return None
        terms = num + den
        if any(type(t) is not list or len(t) != 3 or t[0] != 0
               or any(type(x) is not int for x in t) or t[2] <= 0 for t in terms):
            return None
        (_, n, d), (_, m, e) = terms
        # Lean's literals are in lowest terms with positive denominators.
        if m == 0 or math.gcd(n, d) != 1 or math.gcd(m, e) != 1:
            return None
        return Fraction(n, d) / Fraction(m, e)
    if data == []:
        return Fraction(0)
    if type(data) is not list or len(data) != 2:
        return None
    coefficients, cached = data
    if type(coefficients) is not list or len(coefficients) != 1:
        return None
    value = constant(level - 1, coefficients[0])
    # The cached sign of a nonzero stored value must be its sign.
    if value is None or value == 0 or type(cached) is not int or cached != sign(value):
        return None
    return value


def evaluate(coefficients, x):
    acc = 0 * x
    for c in reversed(coefficients):
        acc = acc * x + c
    return acc


def derivative(coefficients):
    return [i * c for i, c in enumerate(coefficients)][1:]


def selects_least(level, record, found, coefficients):
    """The emitted interval and Thom signs isolate exactly Z3's least root."""
    parts = record.split('|')
    if len(parts) != 6:
        return False
    indices, signs = json.loads(parts[2]), json.loads(parts[3])
    if type(indices) is not list or type(signs) is not list or len(indices) != len(signs):
        return False
    if any(type(i) is not int or i < 1 or i >= len(coefficients) for i in indices) or \
            any(type(t) is not int or t not in (-1, 0, 1) for t in signs) or \
            any(i == 1 and t == 0 for i, t in zip(indices, signs)) or \
            len(set(indices)) != len(indices):
        return False
    bounds = []
    for text in (part.strip() for part in parts[4:6]):
        if text in ('-inf', '+inf'):
            bounds.append(None)
            continue
        value = constant(level, json.loads(text))
        if value is None:
            return False
        bounds.append(value)
    lower, upper = bounds
    if parts[4].strip() == '+inf' or parts[5].strip() == '-inf':
        return False
    if lower is not None and upper is not None and not lower < upper:
        return False

    def bracketed(root):
        if lower is not None and not root * lower.denominator > 0 * root + lower.numerator:
            return False
        if upper is not None and not root * upper.denominator < 0 * root + upper.numerator:
            return False
        return True

    def thom(root):
        # Signs of the monic stage polynomial's derivatives.
        lead = sign(coefficients[-1])
        for index, want in zip(indices, signs):
            poly = coefficients
            for _ in range(index):
                poly = derivative(poly)
            if sign(evaluate(poly, root)) * lead != want:
                return False
        return True

    # The record's signs refer to the descriptor's defining polynomial, which
    # is not emitted. A sign at the stage degree forces that polynomial to
    # have the stage degree, so it is the monic stage polynomial and the signs
    # are checked against it. Otherwise they do not determine the root, which
    # is only accepted when the interval alone selects one root.
    # Signs are always checked against the monic stage polynomial; for a
    # proper factor this can only reject correct output, never accept a
    # wrong root.
    determined = bool(indices) and max(indices) == len(coefficients) - 1
    candidates = [i for i, root in enumerate(found) if bracketed(root)]
    if len(candidates) > 1 and not determined:
        return False
    candidates = [i for i in candidates if thom(found[i])]
    return candidates == [0]


def strict_object(pairs):
    keys = [k for k, _ in pairs]
    if len(set(keys)) != len(keys):
        raise ValueError(f'duplicate keys {keys}')
    return dict(pairs)


def load(line):
    return json.loads(line, object_pairs_hook=strict_object)


def sign(value):
    if value > 0:
        return 1
    if value < 0:
        return -1
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('functional', nargs='*', type=Path,
                        help='functional JSONL outputs to check')
    parser.add_argument('--stages', type=int, action='append', default=[],
                        help='requested stage count, one per functional file')
    args = parser.parse_args()
    expected = []
    data = {}
    for level, (name, root, found, elapsed, coefficients) in enumerate(stages()):
        expected.append(dict(stage=name, roots=len(found), generatorSign=sign(root), z3_nanos=elapsed))
        data[name] = (level, found, coefficients)
    print(json.dumps(dict(oracle='z3rcf', stages=expected)))
    failures = 0
    names = [x['stage'] for x in expected]
    if len(args.stages) != len(args.functional):
        parser.error('give one --stages per functional file')
    if any(not 1 <= n <= len(names) for n in args.stages):
        parser.error(f'--stages must be in 1..{len(names)}')
    for path, wanted in zip(args.functional, args.stages):
        seen, requested = [], None
        lines = path.read_text().splitlines()
        # Exactly one footer, on the last line, after every observation.
        footers = [i for i, line in enumerate(lines) if 'fingerprint' in load(line)]
        footer = load(lines[-1]) if lines else {}
        arms = {load(line).get('arm') for line in lines}
        if footers == [len(lines) - 1] and set(footer) == {'arm', 'stages', 'fingerprint'} \
                and type(footer['fingerprint']) is int and 0 <= footer['fingerprint'] < 2 ** 64 \
                and type(footer['stages']) is int \
                and all(set(load(line)) == {'arm', 'observation'} for line in lines[:-1]) \
                and len(arms) == 1 and footer['arm'] in ('clean', 'eager'):
            requested = footer['stages']
        for line in lines:
            row = load(line)
            if 'observation' not in row:
                continue
            o = row['observation']
            seen.append(o['stage'])
            if o['stage'] not in data:
                failures += 1
                print(json.dumps(dict(file=path.name, stage=o['stage'], agrees=False)))
                continue
            want = next(x for x in expected if x['stage'] == o['stage'])
            level, found, coefficients = data[o['stage']]
            ints = [o['roots'], o['equationSign'], o['generatorSign'], *o['multiplicities']]
            ok = (all(type(v) is int for v in ints) and o['roots'] == want['roots']
                  and type(o['degree']) is int and o['degree'] == len(coefficients) - 1
                  and o['generatorSign'] == want['generatorSign']
                  and o['equationSign'] == 0 and len(o['multiplicities']) == o['roots']
                  and all(m == 1 for m in o['multiplicities'])
                  and o['record'].split('|')[0] == str(o['roots'])
                  and [(type(m), m) for m in json.loads(o['record'].split('|')[1])]
                      == [(int, m) for m in o['multiplicities']]
                  and selects_least(level, o['record'], found, coefficients))
            failures += not ok
            print(json.dumps(dict(file=path.name, arm=row['arm'], stage=o['stage'], agrees=ok)))
        # The stages must be exactly r0, r1, ... in order, as many as requested.
        if seen != names[:wanted] or requested != wanted:
            failures += 1
            print(json.dumps(dict(file=path.name, agrees=False,
                                  error='stage sequence', seen=seen, requested=requested)))
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
