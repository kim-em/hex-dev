#!/usr/bin/env python3
"""Independent Z3 RCF check of the algebraic five-stage tower over Q(eps).

Builds the stages of `bench/HexRealClosure/TowerMeasurements.lean` with the
Z3 RCF API: one positive infinitesimal, then the least real root of each
stage polynomial. For every stage it reports the number of distinct real
roots and the sign of the least root. Given the functional JSONL emitted by
`hexrealclosure_tower functional ARM STAGES`, it checks that every emitted
stage agrees on these two values and that the emitted equation sign is zero.
Elapsed Z3 times are context only, not a comparator target.
"""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
import time

from z3 import z3rcf


def stages():
    """Yield (name, least root, root count, elapsed ns) for r0..r4."""
    ctx = z3rcf.RCFContext() if hasattr(z3rcf, 'RCFContext') else None
    e = z3rcf.MkInfinitesimal(ctx) if ctx is not None else z3rcf.MkInfinitesimal()

    def roots(coefficients):
        began = time.monotonic_ns()
        found = z3rcf.MkRoots(coefficients, ctx) if ctx is not None else z3rcf.MkRoots(coefficients)
        return found, time.monotonic_ns() - began

    one = e - e + 1
    # Ascending coefficient lists, matching TowerMeasurements.lean.
    r0s, t = roots([4 - 2 * e * e, 4 * e, e * e - 4, -2 * e, one])
    r0 = r0s[0]
    yield 'r0', r0, len(r0s), t
    r1s, t = roots([(16 - 20 * e**2 + 8 * e**4 - e**6) * r0 - 8 * e**5 + 32 * e**3 - 32 * e,
                    0 * one, 2 * e**4 - 8 * e**2 + 8])
    r1 = r1s[0]
    yield 'r1', r1, len(r1s), t
    r2s, t = roots([-one, 0 * one, r1, 3 * one, one])
    r2 = r2s[0]
    yield 'r2', r2, len(r2s), t
    r3s, t = roots([-3 * one, 0 * one, 3 * r2, r1, 0 * one, one])
    r3 = r3s[0]
    yield 'r3', r3, len(r3s), t
    r4s, t = roots([-7 * one, one, 2 * one, 0 * one, r3, 8 * one])
    yield 'r4', r4s[0], len(r4s), t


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
    args = parser.parse_args()
    expected = []
    for name, root, count, elapsed in stages():
        expected.append(dict(stage=name, roots=count, generatorSign=sign(root), z3_nanos=elapsed))
    print(json.dumps(dict(oracle='z3rcf', stages=expected)))
    failures = 0
    for path in args.functional:
        for line in path.read_text().splitlines():
            row = json.loads(line)
            if 'observation' not in row:
                continue
            o = row['observation']
            want = next(x for x in expected if x['stage'] == o['stage'])
            ok = (o['roots'] == want['roots'] and o['generatorSign'] == want['generatorSign']
                  and o['equationSign'] == 0 and all(m == 1 for m in o['multiplicities']))
            failures += not ok
            print(json.dumps(dict(file=path.name, arm=row['arm'], stage=o['stage'], agrees=ok)))
    return 1 if failures else 0


if __name__ == '__main__':
    sys.exit(main())
