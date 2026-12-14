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

Usage:
  virtual_subst_coverage.py run --smtlib DIR --work DIR --out results.jsonl
      [--timeout 120] [--jobs 8] [--rerun previous.jsonl]
  virtual_subst_coverage.py summarize results.jsonl [--base full.jsonl]
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures as cf
import json
from pathlib import Path
import sys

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
    s = sub.add_parser('summarize')
    s.add_argument('results')
    s.add_argument('--base', help='the full run a `--rerun` results file refines')
    args = p.parse_args()
    {'run': run, 'summarize': summarize}[args.cmd](args)


if __name__ == '__main__':
    main()
