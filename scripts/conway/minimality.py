#!/usr/bin/env python3
"""Deterministic offline generation of Conway minimality certificates.

For a committed entry C(p, n) every earlier candidate in Conway's order (see
HexConway.Order) needs a reason to fail a Conway condition. This tool finds
the cheapest checkable reason for each candidate and emits Lean modules that
replay the reasons with the packed checker in HexConway.Reject, together with
the theorems isConway_p_n in HexGFqTheory/Minimality/Entries/. The search is
untrusted: Lean checks every emitted code. `--check` verifies that the
committed modules match regeneration; `--analysis` prints candidate counts.

Candidates are enumerated as follows.

* n = 1: every rank below the rank of C(p, 1).
* n >= 2: only ranks congruent to the rank of C(p, 1) modulo p. The degree-one
  norm theorem in HexGFqTheory.Minimality shows that every admissible
  polynomial has this constant coefficient.

Requires SymPy 1.14.0 (scripts/conway/requirements.txt) for factoring p^n - 1.
"""

import argparse
import json
import sys
import tempfile
from functools import lru_cache
from pathlib import Path

import sympy

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent

TAG_ROOT, TAG_ORDER, TAG_FULL, TAG_INCOMPAT, TAG_FACTOR = 0, 1, 2, 3, 4


# ---------------------------------------------------------------------------
# Conway's order

def rank_of(p, n, coeffs):
    """Rank of the monic polynomial with ascending coefficients `coeffs`."""
    r = 0
    for i in reversed(range(n)):
        c = coeffs[i] % p
        d = c if (n - i) % 2 == 0 else (p - c) % p
        r = r * p + d
    return r


def of_rank(p, n, k):
    """Ascending coefficients (with the leading 1) of the rank-k polynomial."""
    out = []
    for i in range(n):
        c = (k // p ** i) % p
        out.append(c if (n - i) % 2 == 0 else (p - c) % p)
    return out + [1]


# ---------------------------------------------------------------------------
# Polynomials over F_p as ascending coefficient lists (trimmed)

def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a


def pmul(a, b, p):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                r[i + j] = (r[i + j] + x * y) % p
    return trim(r)


def pdivmod(a, b, p):
    a = trim(a[:])
    db = len(b) - 1
    inv = pow(b[-1], p - 2, p)
    q = [0] * max(0, len(a) - db)
    while a and len(a) - 1 >= db:
        c = a[-1] * inv % p
        s = len(a) - 1 - db
        q[s] = c
        for j, y in enumerate(b):
            a[s + j] = (a[s + j] - c * y) % p
        trim(a)
    return trim(q), a


def psub(a, b, p):
    r = [0] * max(len(a), len(b))
    for i, x in enumerate(a):
        r[i] = x
    for i, y in enumerate(b):
        r[i] = (r[i] - y) % p
    return trim(r)


def pgcd(a, b, p):
    a, b = trim(a[:]), trim(b[:])
    while b:
        a, b = b, pdivmod(a, b, p)[1]
    if a:
        inv = pow(a[-1], p - 2, p)
        a = [x * inv % p for x in a]
    return a


def ppow(base, e, g, p):
    r, b = [1], pdivmod(base, g, p)[1]
    while e:
        if e & 1:
            r = pdivmod(pmul(r, b, p), g, p)[1]
        b = pdivmod(pmul(b, b, p), g, p)[1]
        e >>= 1
    return r


def peval_at(f, x, g, p):
    """f(x) mod g by Horner."""
    r = []
    for c in reversed(f):
        r = pdivmod(psub(pmul(r, x, p), [(-c) % p], p), g, p)[1]
    return r


def root_of(g, p):
    for a in range(p):
        v = 0
        for c in reversed(g):
            v = (v * a + c) % p
        if v == 0:
            return a
    return None


def split_equal_degree(f, d, p):
    """A proper monic factor of f, a product of irreducibles of degree d.
    Deterministic: trial polynomials x + t, x^2 + t, ... in a fixed order."""
    n = len(f) - 1
    for e in range(1, n):
        for t in range(p ** min(e, 2)):
            a = [t % p, (t // p) % p] if e >= 2 else [t]
            a = trim(a + [0] * (e - len(a)) + [1])
            if p == 2:
                s = a[:]
                acc = a[:]
                for _ in range(d - 1):
                    s = pdivmod(pmul(s, s, p), f, p)[1]
                    acc = trim([(x + y) % 2 for x, y in zip(acc + [0] * len(s), s + [0] * len(acc))])
                b = acc
            else:
                b = psub(ppow(a, (p ** d - 1) // 2, f, p), [1], p)
            h = pgcd(f, b, p)
            if 0 < len(h) - 1 < n:
                return h
    raise SystemExit('equal-degree splitting failed')


def find_factor(g, p, n):
    """A monic proper factor of g, or None when g is irreducible."""
    x = [0, 1]
    xp = x
    for i in range(1, n // 2 + 1):
        xp = ppow(xp, p, g, p)
        h = pgcd(g, psub(xp, x, p), p)
        if len(h) - 1 > 0:
            if len(h) - 1 < n:
                return h
            return split_equal_degree(g, i, p)
    return None


# ---------------------------------------------------------------------------
# Packed encoding, mirroring HexConway.Packed

def bits(p, n):
    return (n * n * p * p * p).bit_length()


def width(p, n):
    b = bits(p, n)
    return b + b + p.bit_length()


def pack(a, W):
    return sum(c << (W * i) for i, c in enumerate(a))


@lru_cache(maxsize=None)
def factor_n(N):
    return sorted(sympy.factorint(N)) if N > 1 else []


def mul_cost(e):
    """Approximate modular multiplications in square-and-multiply."""
    return e.bit_length() + bin(e).count('1') if e else 0


def classify(p, n, k, lower, primes):
    """Cheapest rejection of the rank-k candidate as (tag, payload, factor)."""
    N = p ** n - 1
    if n == 1:
        c = k
        if c == 0:
            return TAG_FULL, 0, None
        for q in sorted(primes, reverse=True):
            if pow(c, N // q, p) == 1:
                return TAG_ORDER, q, None
        raise SystemExit(f'({p},1): rank {k} is primitive')
    g = of_rank(p, n, k)
    a = root_of(g, p)
    if a is not None:
        return TAG_ROOT, a, None
    h = find_factor(g, p, n)
    if h is not None:
        q, r = pdivmod(g, h, p)
        assert not r
        return TAG_FACTOR, 0, (h, q)
    x = [0, 1]
    best = None
    for q in primes:
        d = N // q
        if ppow(x, d, g, p) == [1]:
            c = mul_cost(d)
            if best is None or c < best[0]:
                best = (c, TAG_ORDER, q)
    for idx, (m, rm) in enumerate(lower):
        e = N // (p ** m - 1)
        cm = of_rank(p, m, rm)
        if peval_at(cm, ppow(x, e, g, p), g, p):
            c = mul_cost(e) + m
            if best is None or c < best[0]:
                best = (c, TAG_INCOMPAT, idx)
    if best is None:
        raise SystemExit(f'({p},{n}): rank {k} is admissible')
    return best[1], best[2], None


def load():
    cands = json.load(open(HERE / 'candidates.json'))
    table = {(e['p'], e['n']): e['coeffs'] for e in cands['entries']}
    scope = [tuple(x) for x in json.load(open(HERE / 'scope.json'))]
    return table, scope


def entry_plan(p, n, table):
    """Enumeration of earlier candidates for C(p, n): (r0, step, count, lower)."""
    R = rank_of(p, n, table[(p, n)])
    lower = [(m, rank_of(p, m, table[(p, m)])) for m in range(1, n) if n % m == 0]
    if n == 1:
        return R, 0, 1, R, lower
    r1 = rank_of(p, 1, table[(p, 1)])
    cnt = len(range(r1, R, p))
    return R, r1, p, cnt, lower


def certify(p, n, table):
    R, r0, step, cnt, lower = entry_plan(p, n, table)
    primes = factor_n(p ** n - 1)
    codes, stats = [], {}
    W = width(p, n)
    for j in range(cnt):
        k = r0 + step * j
        tag, pay, fac = classify(p, n, k, lower, primes)
        if tag == TAG_FACTOR:
            pay = pack(fac[0], W) + (pack(fac[1], W) << (W * n))
        codes.append(tag + 8 * pay)
        stats[tag] = stats.get(tag, 0) + 1
    return dict(p=p, n=n, R=R, r0=r0, step=step, codes=codes,
                lower=lower, stats=stats)


def lean_list(xs, indent='      ', width=92):
    """A Lean list literal, wrapped onto lines of at most `width` characters."""
    xs = [str(x) for x in xs]
    if not xs:
        return '[]'
    lines, cur = [], '['
    for i, x in enumerate(xs):
        piece = x + (', ' if i + 1 < len(xs) else ']')
        if len(cur) + len(piece.rstrip()) > width and cur.strip('[ '):
            lines.append(cur.rstrip())
            cur = indent
        cur += piece
    lines.append(cur)
    return '\n'.join(lines)


HEADER = """/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

"""

CHUNK = 256
LANES = 4
MAX_LINES = 1200


def entry_block(cert):
    """Lean source for the minimality proof of one entry, as a list of
    declarations in dependency order."""
    p, n, r0, step, codes, lower = (cert[k] for k in ('p', 'n', 'r0', 'step', 'codes', 'lower'))
    e = f'Hex.Conway.supportedEntry_{p}_{n}'
    out = []
    lname = 'lower_nil'
    if lower:
        lname = f'lower_{p}_{n}'
        term = 'lower_nil'
        for m, r in reversed(lower):
            inner = term if term == 'lower_nil' else f'({term})'
            term = (f'lower_cons (by decide) (by decide) (by decide) isConway_{p}_{m}\n'
                    f'    (by decide +kernel) {inner}')
        rows = lean_list(f'({m}, {r})' for m, r in lower)
        out.append(f'theorem {lname} : Lower {p} {n} {rows} :=\n  {term}\n\n')
    chunks = []
    for c, s in enumerate(range(0, len(codes), CHUNK)):
        part = codes[s:s + CHUNK]
        nm = f'refuted_{p}_{n}_{c}'
        chunks.append(nm)
        out.append(f'theorem {nm} : Refuted {p} {n} {r0} {step} {s} {s + len(part)} :=\n'
                   f'  refuted_of_check {e}.prime {lname}\n'
                   f'    (codes :=\n      {lean_list(part)})\n'
                   f'    (by decide +kernel) (by decide +kernel)\n\n')
    chain = 'refuted_zero'
    for i, nm in enumerate(chunks):
        chain = nm if i == 0 else f'({chain}).trans {nm}'
    divs = [m for m in range(1, n) if n % m == 0]
    compat = 'List.forall_mem_nil _'
    for m in reversed(divs):
        compat = (f'List.forall_mem_cons.mpr ⟨compat_of_entry Hex.Conway.supportedEntry_{p}_{m}\n'
                  f'      {e} isConway_{p}_{m} Hex.Conway.compat_{p}_{m}_{n}\n'
                  f'      (by decide) (by decide) (by decide),\n      {compat}⟩')
    adm = (f'admissible_of_entry {e} Hex.Conway.primitive_{p}_{n} {lean_list(divs)}\n'
           f'      (by decide +kernel)\n      ({compat})')
    if n == 1:
        body = f'  isConway_one\n    ({adm})\n    (({chain}).of_eq (by decide +kernel))'
    else:
        body = (f'  isConway_succ {e}.prime (by decide) isConway_{p}_1\n    ({adm})\n'
                f'    (({chain}).of_eq (by decide +kernel))')
    out.append(f'/-- C({p}, {n}) is the Conway polynomial. -/\n'
               f'theorem isConway_{p}_{n} :\n    IsConway {p} {n} (Hex.Conway.conwayPoly {p} {n} {e}) :=\n'
               f'{body}\n\n')
    return out


def module(imports, body):
    return (HEADER + ''.join(f'public import {i}\n' for i in imports)
            + '\npublic section\n\n/-! Generated by scripts/conway/minimality.py from the committed '
            'scope and source data. -/\n\nset_option maxRecDepth 1000000\n'
            'set_option maxHeartbeats 0\n\nnamespace HexGFqTheory\n\n'
            'open Hex.Conway Minimality\n\n' + body + 'end HexGFqTheory\n')


def generate(root, scope, table):
    """Write the sharded entry proofs and the umbrella module under `root`."""
    base = 'HexGFqTheory.Minimality.Conway'
    folder = root / 'HexGFqTheory' / 'Minimality' / 'Entries'
    folder.mkdir(parents=True, exist_ok=True)
    for old in folder.glob('*.lean'):
        old.unlink()
    have = set(scope)
    by_p = {}
    for p, n in sorted(scope):
        for m in range(1, n):
            if n % m == 0 and (p, m) not in have:
                raise SystemExit(f'({p},{n}): divisor entry ({p},{m}) is not in scope')
        by_p.setdefault(p, []).append(n)
    blocks, weight = {}, {}
    for p, ns in by_p.items():
        blocks[p], weight[p] = [], 0
        for n in sorted(ns):
            cert = certify(p, n, table)
            blocks[p].extend(entry_block(cert))
            weight[p] += max(1, len(cert['codes'])) * n * n * p.bit_length()
    lanes, costs = [[] for _ in range(LANES)], [0] * LANES
    for p in sorted(by_p, key=lambda q: (-weight[q], q)):
        lane = min(range(LANES), key=lambda i: (costs[i], i))
        lanes[lane].append(p)
        costs[lane] += weight[p]
    names = []
    for lane in range(LANES):
        files, cur, lines = [], [], 0
        for b in (b for p in sorted(lanes[lane]) for b in blocks[p]):
            size = b.count('\n')
            if cur and lines + size > MAX_LINES:
                files.append(cur)
                cur, lines = [], 0
            cur.append(b)
            lines += size
        if cur:
            files.append(cur)
        prev = base
        for i, f in enumerate(files):
            nm = f'HexGFqTheory.Minimality.Entries.S{lane}_{i}'
            (folder / f'S{lane}_{i}.lean').write_text(module([prev], ''.join(f)))
            names.append(nm)
            prev = nm
    umbrella = (HEADER + f'public import {base}\n' + ''.join(f'public import {n}\n' for n in names)
                + '\n/-!\nKernel-checked minimality of the committed Conway entries: `isConway_p_n` '
                'states that\n`conwayPoly p n` is the Conway polynomial `C(p, n)` '
                '(`Hex.Conway.IsConway`).\nThe proofs are generated by '
                '`scripts/conway/minimality.py`.\n-/\n')
    (root / 'HexGFqTheory' / 'Minimality.lean').write_text(umbrella)
    return names


def analysis(scope, table):
    """Earlier-candidate counts per degree, derived from the committed data."""
    rows = {}
    for p, n in sorted(scope):
        _, _, _, cnt, _ = entry_plan(p, n, table)
        d = rows.setdefault(n, dict(entries=0, candidates=0, nonzero=0))
        d['entries'] += 1
        d['candidates'] += cnt
        d['nonzero'] += max(0, cnt - 1)
    return rows


def scratch(pairs, out, chunk):
    table, _ = load()
    lines = ['import HexConway.Reject', '', 'set_option maxRecDepth 1000000',
             'set_option maxHeartbeats 0', 'set_option profiler true',
             'set_option profiler.threshold 1', '', 'open Hex.Conway.Reject', '']
    for p, n in pairs:
        cert = certify(p, n, table)
        lower = lean_list(f'({m}, {r})' for m, r in cert['lower'])
        codes = cert['codes']
        for s in range(0, len(codes), chunk):
            part = codes[s:s + chunk]
            lines.append(f'#eval IO.println "== ({p},{n}) chunk {s // chunk}: {len(part)} candidates"')
            lines.append(f'theorem t_{p}_{n}_{s // chunk} : checkRange {p} {n} {lower} '
                         f'{cert["r0"]} {cert["step"]} '
                         f'{s} {lean_list(part)} = true := by decide +kernel')
        print(json.dumps({k: v for k, v in cert.items() if k != 'codes'}))
    Path(out).write_text('\n'.join(lines) + '\n')


def compare(scope, table):
    """Regenerate into a temporary tree and compare with the committed files."""
    with tempfile.TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        generate(tmp, scope, table)
        got = {q.relative_to(tmp) for q in (tmp / 'HexGFqTheory').rglob('*.lean')}
        want = {q.relative_to(ROOT)
                for q in (ROOT / 'HexGFqTheory' / 'Minimality' / 'Entries').glob('*.lean')}
        want.add(Path('HexGFqTheory/Minimality.lean'))
        if got != want:
            raise SystemExit(f'Generated file set differs: {sorted(map(str, got ^ want))}')
        for rel in sorted(got):
            if (tmp / rel).read_bytes() != (ROOT / rel).read_bytes():
                raise SystemExit(f'Generated output differs: {rel}')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--check', action='store_true',
                    help='regenerate into a temporary tree and compare with the committed files')
    ap.add_argument('--only', nargs='+', help='restrict to these p,n pairs (testing)')
    ap.add_argument('--out', type=Path, help='write the generated tree under this root')
    ap.add_argument('--analysis', action='store_true', help='print earlier-candidate counts')
    ap.add_argument('--scratch', nargs='+', help='p,n pairs for a timing file')
    ap.add_argument('--scratch-out', default='/tmp/conway-min-scratch.lean')
    ap.add_argument('--chunk', type=int, default=CHUNK)
    ap.add_argument('--stats', help='write per-entry candidate statistics to this file')
    args = ap.parse_args()
    table, scope = load()
    if args.only:
        scope = [tuple(map(int, x.split(','))) for x in args.only]
    if args.scratch:
        scratch([tuple(map(int, x.split(','))) for x in args.scratch], args.scratch_out, args.chunk)
    elif args.stats:
        rows = []
        for p, n in sorted(scope, key=lambda x: (x[1], x[0])):
            cert = certify(p, n, table)
            rows.append({k: v for k, v in cert.items() if k != 'codes'}
                        | {'count': len(cert['codes'])})
        Path(args.stats).write_text(json.dumps(rows, indent=0))
    elif args.analysis:
        for n, d in sorted(analysis(scope, table).items()):
            print(f"degree {n}: {d['entries']} entries, {d['candidates']} earlier candidates, "
                  f"{d['nonzero']} after the first of each entry "
                  "(x in degree one, trace zero in degree two)")
    elif args.check:
        compare(scope, table)
        print(f'Minimality proofs for {len(scope)} entries are up to date')
    else:
        names = generate(args.out or ROOT, scope, table)
        print(f'Generated minimality proofs for {len(scope)} entries in {len(names)} modules')


if __name__ == '__main__':
    main()


# ---------------------------------------------------------------------------
# A Python mirror of HexConway.Packed / HexConway.Reject, for debugging.

class Ctx:
    def __init__(self, p, n, neg):
        self.p, self.n = p, n
        b = bits(p, n)
        self.s = b + p.bit_length()
        self.W = b + self.s
        self.mu = (2 ** self.s + p - 1) // p
        W = self.W
        ones = (2 ** (W * 2 * n) - 1) // (2 ** W - 1)
        self.mask = (2 ** W - 2 ** self.s) * ones
        self.over = (2 ** W - 2 ** b) * ones
        self.neg = neg
        r = 1 << (W * (2 * n - 2))
        q = 0
        for j in reversed(range(n - 1)):
            t = ((r >> (W * (n + j))) & ((1 << W) - 1)) % p
            r = (r & ((1 << (W * (n + j))) - 1)) + ((t * (neg & ((1 << (W * n)) - 1))) << (W * j))
            q += t << (W * j)
        self.quo = q

    def norm(self, x):
        return x - self.p * (((x * self.mu) & self.mask) >> self.s)

    def canon(self, k, x):
        return x >> (self.W * k) == 0 and x & self.over == 0 and self.norm(x) == x

    def mul(self, x, y):
        P = x * y
        Q = self.norm(((P >> (self.W * self.n)) * self.quo) >> (self.W * (self.n - 2)))
        return self.norm(P + Q * self.neg)

    def mu_ok(self):
        return self.canon(self.n - 1, self.quo) and (self.norm((1 << (self.W * (2 * self.n - 2))) + self.quo * self.neg) >> (self.W * self.n)) == 0

    def pow_x(self, e):
        acc, base = 1, 1 << self.W
        while e:
            if e & 1:
                acc = self.mul(acc, base)
            base = self.mul(base, base)
            e >>= 1
        return acc
