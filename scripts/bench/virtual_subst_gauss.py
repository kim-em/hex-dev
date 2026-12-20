#!/usr/bin/env python3
"""Paired before/after timings of `virtual_subst` across two checkouts.

Each goal is elaborated in both trees, as one file of three copies, by
`lake env lean --setup` with the setup `lake build HexVirtualSubstTests` writes
for `HexVirtualSubstTheory.Tests`, so the eliminator runs as native code in
both. The arms are adjacent on one leased CPU, in `AB` order on even trials and
`BA` on odd ones. Every completed run is retained. A run records its wall time
and the profiler's cumulative `tactic execution` and `type checking` (kernel)
times. `Identity` and `Chain` have pivots: before Gauss elimination the
quadratic test points apply, after it the root of the equation is
substituted. `AmGm` has none and measures the cost of looking for one.

Usage:
  virtual_subst_gauss.py --base TREE --out results.jsonl [--samples 4] [--cpu N]
  virtual_subst_gauss.py --summarize results.jsonl
"""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import re
import signal
import statistics
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from scripts.bench.cpu_lease import cpu_lease  # noqa: E402

GOALS = {
    'Identity': '∀ a b x : ℝ, x = a + b → x ^ 2 - 2 * a * x + a ^ 2 = b ^ 2',
    'Chain': '∀ x y z : ℝ, x = 1 → y = 2 * x → z = x + y → z ≥ 3',
    'AmGm': '∀ x y : ℝ, x ^ 2 + y ^ 2 ≥ 2 * x * y',
}
COPIES = 3
SETUP = Path('.lake/build/ir/HexVirtualSubstTheory/Tests.setup.json')
PHASES = ('tactic execution', 'type checking')


def source(goal: str) -> str:
    return ('import HexVirtualSubstTheory\nset_option profiler true\n' +
            ''.join(f'theorem goal{i} : {goal} := by virtual_subst\n' for i in range(COPIES)))


def seconds(value: str, unit: str) -> float:
    return float(value) / 1000 if unit == 'ms' else float(value)


def run_arm(tree: Path, path: Path, cpu: int, timeout: int) -> dict:
    """One run. A timeout kills the run's process group and is recorded as a
    failed run; a phase the profiler does not report is `None`."""
    cmd = ['taskset', '-c', str(cpu), 'lake', 'env', 'lean', '--setup', str(tree / SETUP),
           str(path)]
    start = time.monotonic()
    p = subprocess.Popen(cmd, cwd=tree, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                         text=True, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return {'wall_s': time.monotonic() - start, 'tactic_s': None, 'kernel_s': None,
                'ok': False, 'errors': [f'timed out after {timeout} s']}
    wall = time.monotonic() - start
    cumulative = out.partition('cumulative profiling times:')[2]
    phases = {}
    for name in PHASES:
        m = re.search(rf'^\s*{name} ([0-9.]+)(ms|s)$', cumulative, re.M)
        phases[name] = seconds(*m.groups()) if m else None
    errors = [line for line in out.splitlines() if ': error' in line]
    return {'wall_s': wall, 'tactic_s': phases['tactic execution'],
            'kernel_s': phases['type checking'], 'ok': p.returncode == 0 and not errors,
            'errors': errors[:3]}


def measure(args) -> None:
    trees = {'A': Path(args.base).resolve(), 'B': ROOT}
    for arm, tree in trees.items():
        if not (tree / SETUP).exists():
            sys.exit(f'{tree / SETUP} is missing: run `lake build HexVirtualSubstTests` there')
    out = Path(args.out).resolve()
    if out.is_relative_to(ROOT):
        sys.exit('choose an output path outside the repository')
    cpu, lease = cpu_lease(args.cpu)
    try:
        with open(out, 'x') as fh, tempfile.TemporaryDirectory() as tmp:
            for trial in range(args.samples):
                order = 'AB' if trial % 2 == 0 else 'BA'
                for name, goal in GOALS.items():
                    path = Path(tmp) / f'{name}.lean'
                    path.write_text(source(goal))
                    for arm in order:
                        r = run_arm(trees[arm], path, cpu, args.timeout)
                        r.update(goal=name, arm=arm, trial=trial, order=order, cpu=cpu,
                                 loadavg=os.getloadavg())
                        fh.write(json.dumps(r, sort_keys=True) + '\n')
                        fh.flush()
                        print(name, arm, trial, f"{r['wall_s']:.2f}s", 'ok' if r['ok'] else 'FAIL',
                              file=sys.stderr)
    finally:
        lease.close()


def summarize(path: str) -> None:
    rows = [json.loads(line) for line in open(path)]
    print('goal      metric    before (A)  after (B)   paired delta (median)')
    for name in GOALS:
        for metric in ('wall_s', 'tactic_s', 'kernel_s'):
            def value(r):
                return r[metric] if r['ok'] and r.get(metric) is not None else None
            arm = {a: [value(r) for r in rows if r['goal'] == name and r['arm'] == a
                       and value(r) is not None] for a in 'AB'}
            trials = sorted({r['trial'] for r in rows if r['goal'] == name})
            deltas = []
            for t in trials:
                v = {r['arm']: value(r) for r in rows
                     if r['goal'] == name and r['trial'] == t and value(r) is not None}
                if len(v) == 2:
                    deltas.append(v['B'] - v['A'])
            if arm['A'] and arm['B'] and deltas:
                print(f'{name:9} {metric:9} {statistics.median(arm["A"]):9.3f}  '
                      f'{statistics.median(arm["B"]):9.3f}   {statistics.median(deltas):+.3f} '
                      f'(n={len(deltas)})')
            else:
                print(f'{name:9} {metric:9} no paired samples')
    failed = [r for r in rows if not r['ok']]
    if failed:
        print(f'{len(failed)} failed runs:', {(r["goal"], r["arm"]) for r in failed})


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--base')
    p.add_argument('--out')
    p.add_argument('--samples', type=int, default=4)
    p.add_argument('--timeout', type=int, default=600)
    p.add_argument('--cpu', type=int)
    p.add_argument('--summarize')
    args = p.parse_args()
    if args.summarize:
        summarize(args.summarize)
    elif args.base and args.out:
        measure(args)
    else:
        p.error('give --base and --out, or --summarize')


if __name__ == '__main__':
    main()
