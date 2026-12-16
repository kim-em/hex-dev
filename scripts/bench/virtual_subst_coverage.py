#!/usr/bin/env python3
"""Coverage of quadratic virtual substitution over the `nra` sweep instances.

The instances, their selection and their translation to Lean propositions are
those of `scripts/bench/coverings_sweep.py` (the smallest SMT-LIB QF_NRA files
of the MetiTarski, hycomp, zankl and kissing families, and the HexCoverings
search corpus). Every case of an instance is a closed sentence
`∀ x, ¬ (A₁ ∧ … ∧ A_k)`. The tactic `vs_coverage`
(`conformance/HexVirtualSubstTheory/Coverage.lean`, run by `lake env lean` on a
generated file per instance) reifies each case and runs
the compiled prenex eliminator in the reified order, in every order of its
quantifier block, and in the variable orders it defines, and describes the
step the greedy order refuses. `lean` loads the
setup file `lake build HexVirtualSubstCoverage` writes for that module, so the
eliminator runs as native code. Nothing is timed: the outputs are counts, so
jobs run in parallel, each under a wall-clock timeout. `--rerun` restricts a
run to the instances a previous results file has not decided in the reified
order.

`e2e` runs the tactic itself, `virtual_subst` with its `rcf` hand-off by
default, on every case, in the checkout `--tree`, with the setup that building
the tactic's test module writes there; `--tactic` runs `rcf`, `nra` or `cad`
instead, and `--names` restricts the instances. A case is proved when its theorem
elaborates and the kernel accepts it, false when the tactic reports a false
closed verdict, and otherwise declined, or timed out with the instance.
`compare` tallies e2e runs of several checkouts over the instances they share.

Usage:
  virtual_subst_coverage.py run --smtlib DIR --work DIR --out results.jsonl
      [--timeout 120] [--jobs 8] [--rerun previous.jsonl]
  virtual_subst_coverage.py summarize results.jsonl [--base full.jsonl]
  virtual_subst_coverage.py e2e --smtlib DIR --work DIR --tree DIR --out e2e.jsonl
      [--timeout 600] [--jobs 6] [--tactic virtual_subst] [--names FILE]
  virtual_subst_coverage.py compare NAME=e2e.jsonl ...
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures as cf
import json
from pathlib import Path
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from scripts.bench.coverings_sweep import bounded, instances  # noqa: E402

SETUP = ROOT / '.lake/build/ir/HexVirtualSubstTheory/Coverage.setup.json'
HEADER = 'import HexVirtualSubstTheory.Coverage\nset_option maxHeartbeats 0\nopen Classical\n'


# Cheapest first: a timeout keeps the analyses that completed.
ANALYSES = ('base', 'smallest', 'greedy', 'any_order')


def one(rec, prop: Path | None, timeout: int):
    if rec.get('translation') != 'ok':
        return {**rec, 'cases_out': []}
    if prop is None:
        return {**rec, 'cases_out': [], 'folded_all': True}
    cases = [line for line in prop.read_text().splitlines() if line.strip()]
    src = prop.with_suffix('.lean')
    src.write_text(HEADER + ''.join(
        f'theorem case{i}_{a} : True := by vs_coverage {i} {a} {c}\n'
        for a in ANALYSES for i, c in enumerate(cases)))
    stdout, stderr, timed_out = bounded(['lake', 'env', 'lean', '--setup', str(SETUP), str(src)],
                                        timeout)
    out = [{} for _ in cases]
    errors = []
    for line in stdout.splitlines():
        # A record is a bare JSON line; an error names its file position.
        if line.startswith('{'):
            try:
                r = json.loads(line)
            except json.JSONDecodeError:
                continue
            out[r.pop('case')].update(r)
        elif ': error: ' in line:
            errors.append(line.partition(': error: ')[2])
    return {**rec, 'cases_out': out, 'errors': errors, 'timed_out': timed_out,
            'stderr': stderr[-1000:] if errors or timed_out else ''}


def run(args):
    if not SETUP.exists():
        sys.exit(f'{SETUP} is missing: run `lake build HexVirtualSubstCoverage`')
    jobs = instances(Path(args.smtlib), Path(args.work))
    if args.rerun:
        done = {r['name'] for r in map(json.loads, open(args.rerun))
                if isinstance(v := verdict(r), list)
                and all(c.get('base', {}).get('outcome') == 'success' for c in v)}
        jobs = [j for j in jobs if j[0]['name'] not in done]
    with open(args.out, 'x') as f, cf.ThreadPoolExecutor(args.jobs) as pool:
        for res in pool.map(lambda j: one(j[0], j[1], args.timeout), jobs):
            f.write(json.dumps(res) + '\n')
            f.flush()


def verdict(rec):
    """The instance's cases, or why there are none to classify. An analysis a
    timeout cut off is absent from its case."""
    if rec.get('translation') != 'ok':
        return None
    if rec.get('folded_all'):
        return 'folded'
    cases = rec['cases_out']
    if rec.get('errors') or len(cases) < rec.get('cases', 0) or not all(cases) \
            or any('error' in c for c in cases):
        return 'incomplete'
    return cases


STRATEGIES = ('base', 'smallest')


# The tactic's default `maxDegree` for a residual handed to `rcf`.
RCF_MAX_DEGREE = 1024


def closed(o, rcf):
    """The closed answer of an outcome, or `None`. With `rcf`, a residual with
    one binder left, within the tactic's degree cap, counts as decided, as the
    tactic hands it to `rcf`. That count is optimistic: it does not run `rcf`
    or replay its certificate."""
    if o is None:
        return None
    if o['outcome'] == 'success':
        return o['closed']
    if rcf and o['outcome'] == 'residual' and o['left'] == 1 and \
            o.get('exponent', 0) <= RCF_MAX_DEGREE:
        return 'rcf'
    return None


def decided(c, strategy, rcf):
    """The answer of the reified order, and failing that of `strategy`."""
    d = closed(c.get('base'), rcf)
    return d if d is not None or strategy == 'base' else closed(c.get(strategy), rcf)


def summarize(args):
    rows = [json.loads(line) for line in open(args.results)]
    if args.base:
        # Instances absent from a `--rerun` file keep their earlier record.
        seen = {r['name'] for r in rows}
        rows += [r for r in map(json.loads, open(args.base)) if r['name'] not in seen]
    tally = collections.Counter()
    blocks = collections.Counter()
    for rec in rows:
        v = verdict(rec)
        if v in (None, 'folded', 'incomplete'):
            tally[v or 'untranslated'] += 1
            continue
        status = rec.get('status', 'unknown')
        tally['instances'] += 1
        tally[f'instances {status}'] += 1
        for strat in STRATEGIES:
            for rcf in (False, True):
                ds = [decided(c, strat, rcf) for c in v]
                if any(d is None for d in ds):
                    continue
                key = strat + (' + rcf' if rcf else '')
                tally[f'{key}: {status}'] += 1
                # A closed answer must agree with the instance's recorded status
                # (the SMT-LIB `status`, or the corpus verdict): every case of
                # an unsat instance holds, and some case of a sat instance fails.
                vals = [d for d in ds if d != 'rcf']
                if (status == 'unsat' and False in vals) or \
                        (status == 'sat' and vals == ds and all(vals)):
                    tally[f'{key}: MISMATCH'] += 1
        if any(c.get('greedy') is False for c in v):
            # The first refused case of the instance.
            c = next(c for c in v if c.get('greedy') is False)
            b = c['block']
            r = b['step']
            key = [status, r['reason']]
            if r['reason'] == 'degreeExceeded':
                d = b['degree']
                key.append('deg3' if d == 3 else 'deg4' if d == 4 else 'deg5+')
                if b['even'] and d // 2 <= 2:
                    key.append('even-reducible')
                if b['eq_linear']:
                    key.append('eq-linear')
                elif b['eq_quadratic']:
                    key.append('eq-quadratic')
            key.append(f"left={b['left']}")
            blocks[' '.join(key)] += 1
    for k in sorted(tally):
        print(f'{tally[k]:4d}  {k}')
    print('greedy-order refusals:')
    for k, n in blocks.most_common():
        print(f'{n:4d}  {k}')


# Per tactic: the module imported, the built module whose setup supplies the
# native code, and how the tactic's checked false verdicts read.
E2E_TACTICS = {
    'virtual_subst': ('HexVirtualSubstTheory', 'HexVirtualSubstTheory/Tests',
                      ('the closed computation is false',)),
    'rcf': ('HexRealTactic', 'HexRealTactic/Tests',
            ('the goal is false', 'sentence is false', 'the closed computation is false')),
    'nra': ('HexCoveringsTheory', 'HexCoveringsTheory/TacticTests', ('the goal is false',)),
    'cad': ('HexCADTheory', 'HexCADTheory/TacticTests', ('the goal is false',)),
}


def e2e_setup(tactic: str) -> Path:
    return Path('.lake/build/ir') / f'{E2E_TACTICS[tactic][1]}.setup.json'


def e2e_one(rec, prop: Path | None, tree: Path, timeout: int, tactic: str = 'virtual_subst'):
    if rec.get('translation') != 'ok':
        return {**rec, 'cases_out': []}
    if prop is None:
        return {**rec, 'cases_out': [], 'folded_all': True}
    cases = [line for line in prop.read_text().splitlines() if line.strip()]
    src = prop.with_suffix('.e2e.lean')
    module, _, false_verdicts = E2E_TACTICS[tactic]
    header = f'import {module}\nset_option maxHeartbeats 0\nopen Classical\n'
    first = header.count('\n') + 1
    # Case `i` is the theorem on line `first + 2 i`, followed by its marker.
    src.write_text(header + ''.join(
        f'theorem case{i} : {c} := by {tactic}\n#print "vs-case {i}"\n'
        for i, c in enumerate(cases)))
    t0 = time.monotonic()
    stdout, stderr, timed_out = bounded(
        ['lake', 'env', 'lean', '--setup', str(tree / e2e_setup(tactic)), str(src)], timeout,
        cwd=tree)
    wall = time.monotonic() - t0
    # A case without a marker or an error was cut off by the timeout, or lost
    # to a crash of the run (`unfinished`).
    out = [{'outcome': 'timeout' if timed_out else 'unfinished'} for _ in cases]
    done, errors = set(), {}
    for line in stdout.splitlines():
        if line.startswith('vs-case '):
            # A marker the kill cut short is not counted.
            field = line[len('vs-case '):].strip()
            if field.isdigit() and int(field) < len(cases):
                done.add(int(field))
        elif line.startswith(f'{src}:') and ': error: ' in line:
            row = int(line[len(str(src)) + 1:].split(':')[0])
            msg = line.partition(': error: ')[2]
            i = (row - first) // 2
            if 0 <= i < len(cases) and i not in errors:
                false = any(v in msg for v in false_verdicts)
                errors[i] = {'outcome': 'false' if false else 'declined',
                             'message': msg[:400]}
    for i in done:
        out[i] = {'outcome': 'proved'}
    # An error is reported once its theorem has finished, marker or not.
    for i, e in errors.items():
        out[i] = e
    crashed = not timed_out and any(c['outcome'] == 'unfinished' for c in out)
    return {**rec, 'cases_out': out, 'timed_out': timed_out, 'wall_s': wall,
            'stderr': (stderr or stdout)[-2000:] if timed_out or crashed else ''}


def e2e(args):
    tree = Path(args.tree).resolve()
    setup = tree / e2e_setup(args.tactic)
    if not setup.exists():
        sys.exit(f'{setup} is missing: build `{E2E_TACTICS[args.tactic][1]}` there')
    jobs = instances(Path(args.smtlib), Path(args.work).resolve())
    if args.names:
        names = {line.strip() for line in open(args.names) if line.strip()}
        jobs = [j for j in jobs if j[0]['name'] in names]
    with open(args.out, 'x') as f, cf.ThreadPoolExecutor(args.jobs) as pool:
        for res in pool.map(lambda j: e2e_one(j[0], j[1], tree, args.timeout, args.tactic), jobs):
            f.write(json.dumps(res) + '\n')
            f.flush()


def e2e_verdict(rec):
    """`decided`, `undecided` or `MISMATCH` for an instance with cases, else
    `None`. An unsat instance is decided when every case is proved, a sat one
    when some case is reported false."""
    cs = rec.get('cases_out') or []
    if not cs:
        return None
    outs = [c['outcome'] for c in cs]
    status = rec.get('status')
    if status == 'unsat':
        if 'false' in outs:
            return 'MISMATCH'
        return 'decided' if all(o == 'proved' for o in outs) else 'undecided'
    if status == 'sat':
        if all(o == 'proved' for o in outs):
            return 'MISMATCH'
        return 'decided' if 'false' in outs else 'undecided'
    return None


def compare(args):
    runs = {}
    for spec in args.runs:
        name, _, path = spec.partition('=')
        runs[name] = {r['name']: r for r in map(json.loads, open(path))}
    names = set.intersection(*(set(r) for r in runs.values()))
    names = sorted(n for n in names if all(e2e_verdict(r[n]) for r in runs.values()))
    print(f'{len(names)} instances with cases in every run')
    for status in ('unsat', 'sat'):
        ns = [n for n in names if next(iter(runs.values()))[n].get('status') == status]
        print(f'{status} ({len(ns)}):')
        base = None
        for name, r in runs.items():
            dec = {n for n in ns if e2e_verdict(r[n]) == 'decided'}
            bad = [n for n in ns if e2e_verdict(r[n]) == 'MISMATCH']
            outs = collections.Counter(c['outcome'] for n in ns for c in r[n]['cases_out'])
            line = f'  {name}: {len(dec)} decided; cases {dict(sorted(outs.items()))}'
            if bad:
                line += f'; MISMATCH {bad}'
            if base is not None:
                line += f'; gained {sorted(dec - base)}; lost {sorted(base - dec)}'
            print(line)
            base = dec if base is None else base


def main():
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    sub = p.add_subparsers(dest='cmd', required=True)
    r = sub.add_parser('run')
    r.add_argument('--smtlib', required=True)
    r.add_argument('--work', required=True)
    r.add_argument('--out', required=True)
    r.add_argument('--timeout', type=int, default=120)
    r.add_argument('--jobs', type=int, default=8)
    r.add_argument('--rerun')
    e = sub.add_parser('e2e')
    e.add_argument('--smtlib', required=True)
    e.add_argument('--work', required=True)
    e.add_argument('--tree', required=True)
    e.add_argument('--out', required=True)
    e.add_argument('--timeout', type=int, default=600)
    e.add_argument('--jobs', type=int, default=6)
    e.add_argument('--tactic', choices=sorted(E2E_TACTICS), default='virtual_subst')
    e.add_argument('--names', help='file of instance names to run (default: all)')
    c = sub.add_parser('compare')
    c.add_argument('runs', nargs='+', metavar='NAME=e2e.jsonl')
    s = sub.add_parser('summarize')
    s.add_argument('results')
    s.add_argument('--base', help='the full run a `--rerun` results file refines')
    args = p.parse_args()
    {'run': run, 'summarize': summarize, 'e2e': e2e, 'compare': compare}[args.cmd](args)


if __name__ == '__main__':
    main()
