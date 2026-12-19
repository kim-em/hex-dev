#!/usr/bin/env python3
"""Check that the EIO entry points of HexCoverings and HexCAD reach only `factorsEIO`.

Walks the call graph of the generated C (`.lake/build/ir/HexCoverings/*.c` and
`.lake/build/ir/HexCAD/*.c`, after `lake build HexCoverings HexCAD`), starting
from `solveEIO`, `qeRunEIO` and `proveEIO`. It prints every reachable function
that references the generic factorization: `factorsM`, the unspecialized
`factorsCore` or its specialization under `factorsM`, or the low-priority
generic `Factorizer` instance. The generic
path keeps the monad dictionary on the native stack for the whole
factorization. A closed term is reached through its `_init_` function or its
static initializer.
"""
import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HEADER = re.compile(r'^(?:LEAN_EXPORT |static |const )*\w+\*? (\w+)\([^;]*\)\{$')
STATIC = re.compile(r'^(?:LEAN_EXPORT |static )*const \w+\*? (lp_\w+) = ')
GENERIC = re.compile(
    r'lp_Hex_Hex_Coverings_Poly_factorsM'
    r'|lp_Hex_Hex_Coverings_Poly_factorsCore(?:___redArg)?(?:___boxed)?(?!\w)'
    r'|factorsCore___at___00Hex_Coverings_Poly_factorsM'
    r'|instFactorizerOfMonad')
ENTRIES = ('Coverings_solveEIO', 'CAD_qeRunEIO', 'CAD_Cert_proveEIO')
ROOTS = re.compile(r'_(' + '|'.join(ENTRIES) + r')(___redArg)?(___boxed)?$')


def bodies(ir: Path) -> dict[str, tuple[Path, str]]:
    """Each C function body runs from its header to the next header; a closed term's
    `_init_` body and a static object's initializer belong to the term."""
    defs: dict[str, tuple[Path, list[str]]] = {}
    for f in sorted([*ir.glob('HexCoverings/*.c'), *ir.glob('HexCAD/*.c')]):
        cur = None
        with f.open() as h:
            for line in h:
                m = HEADER.match(line.rstrip('\n'))
                if m:
                    cur = m.group(1).removeprefix('_init_')
                    defs.setdefault(cur, (f, []))
                    continue
                m = STATIC.match(line)
                if m:
                    name = m.group(1).removesuffix('_value')
                    defs.setdefault(name, (f, []))[1].append(line[m.end():])
                    defs.setdefault(m.group(1), (f, []))[1].append(line[m.end():])
                elif cur is not None:
                    defs[cur][1].append(line)
    return {n: (f, ''.join(b)) for n, (f, b) in defs.items()}


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument('--ir', type=Path, default=ROOT / '.lake/build/ir')
    args = ap.parse_args()
    defs = bodies(args.ir)
    calls = {n: set(re.findall(r'\b(lp_\w+)\b', b)) for n, (_, b) in defs.items()}
    roots = [n for n in defs if ROOTS.search(n)]
    missing = [e for e in ENTRIES if not any(re.search('_' + e + r'(___redArg)?$', n) for n in roots)]
    if missing:
        print('missing entry points:', ', '.join(missing))
        return 1
    seen = set(roots)
    stack = list(roots)
    hits = set()
    while stack:
        n = stack.pop()
        for c in calls.get(n, ()):
            if GENERIC.search(c):
                hits.add((n, c))
            elif c in defs and c not in seen:
                seen.add(c)
                stack.append(c)
    print(f'roots {len(roots)} reachable {len(seen)} generic references {len(hits)}')
    for n, c in sorted(hits):
        print(f'  {defs[n][0].relative_to(args.ir)}: {n} -> {c}')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
