#!/usr/bin/env python3
"""The `rcf` front-end against each of its methods alone on SMT-LIB instances.

The instances are named in a list file (one `coverings_sweep` instance name per
line; `reports/data/hex-real-tactic-sweep-instances.txt` is the 53-instance
list) and translated by `scripts/bench/coverings_sweep.py`, as the
`virtual_subst_coverage.py e2e` run does. Every case of an instance becomes
`theorem caseI : P := by T` for each arm's tactic `T`:

- `rcf`: the front-end, dispatching over all five methods;
- `rcf_univariate`: `rcf (method := .rcf)`, the univariate real-coefficient method;
- `psatz`: `rcf (method := .psatz)`, the Positivstellensatz method;
- `virtual_subst`, `nra`, `cad`: the tactics themselves, with their own defaults.

An instance is one job. Its arms run back to back, each one `lake env lean`
process pinned with `taskset` to the CPU the job holds, in arm order on
even-numbered instances and in reverse order on odd ones. CPUs are assigned
round-robin from the process's affinity set, never two jobs on one CPU, without
regard to how busy they are; the load average at the start of each arm is kept
as context. Every completed arm is written out.

An unsat instance is decided by an arm when every case is proved, a sat one when
some case gets a checked false verdict (`virtual_subst_coverage.e2e_verdict`).

    python3 scripts/bench/real_tactic_sweep.py run --smtlib DIR --work DIR \\
        --names reports/data/hex-real-tactic-sweep-instances.txt --out runs.jsonl
    python3 scripts/bench/real_tactic_sweep.py table runs.jsonl

Run from the repository root after `lake build HexRealTacticTests`.
"""

from __future__ import annotations

import argparse
import collections
import concurrent.futures as cf
import json
import os
from pathlib import Path
import sys
import threading
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))

from scripts.bench.coverings_sweep import bounded, instances  # noqa: E402
from scripts.bench.virtual_subst_coverage import e2e_verdict  # noqa: E402

SETUP = ROOT / '.lake/build/ir/HexRealTactic/Tests.setup.json'
HEADER = 'import HexRealTactic\nset_option maxHeartbeats 0\nopen Classical\n'

ARMS = {
    'rcf': 'rcf',
    'rcf_univariate': 'rcf (method := .rcf)',
    'psatz': 'rcf (method := .psatz)',
    'virtual_subst': 'virtual_subst',
    'nra': 'nra',
    'cad': 'cad',
}

# The beginnings of the methods' checked false verdicts, and of the front-end's.
FALSE = ('rcf: the goal is false', 'rcf: the existential sentence is false',
         'rcf: the universal sentence is false', 'the closed computation is false',
         'nra: the goal is false', 'cad: the goal is false',
         'cad: the stated answer disagrees with the elimination')


class Cpus:
    """One CPU per concurrent job, round-robin over the affinity set (CPU 0 last)."""

    def __init__(self):
        cpus = sorted(os.sched_getaffinity(0))
        self.order = [c for c in cpus if c != 0] + [c for c in cpus if c == 0]
        self.next = 0
        self.held: set[int] = set()
        self.lock = threading.Lock()

    def take(self) -> int:
        with self.lock:
            while True:
                cpu = self.order[self.next % len(self.order)]
                self.next += 1
                if cpu not in self.held:
                    self.held.add(cpu)
                    return cpu

    def give(self, cpu: int):
        with self.lock:
            self.held.discard(cpu)


def run_arm(rec, prop: Path, arm: str, cpu: int, timeout: int) -> dict:
    cases = [line for line in prop.read_text().splitlines() if line.strip()]
    src = prop.with_suffix(f'.{arm}.lean')
    first = HEADER.count('\n') + 1
    # Case `i` is the theorem on line `first + 2 i`, followed by its marker.
    src.write_text(HEADER + ''.join(
        f'theorem case{i} : {c} := by {ARMS[arm]}\n#print "rt-case {i}"\n'
        for i, c in enumerate(cases)))
    load = os.getloadavg()
    t0 = time.monotonic()
    stdout, stderr, timed_out = bounded(
        ['taskset', '-c', str(cpu), 'lake', 'env', 'lean', '--setup', str(SETUP), str(src)],
        timeout)
    wall = time.monotonic() - t0
    out = [{'outcome': 'timeout' if timed_out else 'unfinished'} for _ in cases]
    done, errors = set(), {}
    for line in stdout.splitlines():
        if line.startswith('rt-case '):
            field = line[len('rt-case '):].strip()
            if field.isdigit() and int(field) < len(cases):
                done.add(int(field))
        elif line.startswith(f'{src}:') and ': error: ' in line:
            row = int(line[len(str(src)) + 1:].split(':')[0])
            msg = line.partition(': error: ')[2]
            i = (row - first) // 2
            if 0 <= i < len(cases) and i not in errors:
                errors[i] = {'outcome': 'false' if any(v in msg for v in FALSE) else 'declined',
                             'message': msg[:400]}
    for i in done:
        out[i] = {'outcome': 'proved'}
    for i, e in errors.items():
        out[i] = e
    crashed = not timed_out and any(c['outcome'] == 'unfinished' for c in out)
    res = {k: rec[k] for k in ('family', 'name', 'status', 'sha256', 'cases') if k in rec}
    res.update(arm=arm, cpu=cpu, loadavg=load, cases_out=out, timed_out=timed_out,
               wall_s=wall, stderr=(stderr or stdout)[-2000:] if timed_out or crashed else '')
    res['verdict'] = e2e_verdict(res)
    return res


def run(args):
    if not SETUP.exists():
        sys.exit(f'{SETUP} is missing: run `lake build HexRealTacticTests`')
    names = [n.strip() for n in Path(args.names).read_text().splitlines() if n.strip()]
    by_name = {r['name']: (r, p) for r, p in instances(Path(args.smtlib),
                                                        Path(args.work).resolve())}
    missing = [n for n in names if n not in by_name]
    if missing:
        sys.exit(f'not in the coverings sweep: {missing}')
    arms = list(ARMS)
    cpus = Cpus()
    lock = threading.Lock()

    def job(k: int, name: str, fh):
        rec, prop = by_name[name]
        if rec.get('translation') != 'ok' or prop is None:
            return
        cpu = cpus.take()
        try:
            order = arms if k % 2 == 0 else arms[::-1]
            for arm in order:
                r = run_arm(rec, prop, arm, cpu, args.timeout)
                r['order'] = 'forward' if k % 2 == 0 else 'reverse'
                with lock:
                    fh.write(json.dumps(r) + '\n')
                    fh.flush()
                print(f'{name} {arm}: {r["verdict"]} {r["wall_s"]:.0f} s cpu {cpu}', flush=True)
        finally:
            cpus.give(cpu)

    with open(args.out, 'a') as fh, cf.ThreadPoolExecutor(args.jobs) as pool:
        for f in [pool.submit(job, k, n, fh) for k, n in enumerate(names)]:
            f.result()


def table(args):
    rows = collections.defaultdict(dict)
    meta = {}
    for line in open(args.runs):
        r = json.loads(line)
        rows[r['name']][r['arm']] = r
        meta[r['name']] = r
    arms = list(ARMS)
    singles = [a for a in arms if a != 'rcf']

    def cell(r):
        if r is None:
            return '-'
        v = r['verdict']
        mark = {'decided': 'yes', 'undecided': 'no', 'MISMATCH': 'MISMATCH'}.get(v, '?')
        if v != 'decided' and r['timed_out']:
            mark = 'timeout'
        return f'{mark} {r["wall_s"]:.0f}s'

    print('| instance | status | ' + ' | '.join(arms) + ' |')
    print('|' + '---|' * (len(arms) + 2))
    losses, totals = [], collections.Counter()
    for name in sorted(rows):
        rs = rows[name]
        print(f'| {name} | {meta[name]["status"]} | '
              + ' | '.join(cell(rs.get(a)) for a in arms) + ' |')
        for a in arms:
            totals[a] += bool(rs.get(a) and rs[a]['verdict'] == 'decided')
        rcf_dec = rs.get('rcf') and rs['rcf']['verdict'] == 'decided'
        by = [a for a in singles if rs.get(a) and rs[a]['verdict'] == 'decided']
        if by and not rcf_dec:
            losses.append((name, by))
        totals['any single'] += bool(by)
    print('| **decided** | | ' + ' | '.join(str(totals[a]) for a in arms) + ' |')
    print(f'\nany single method: {totals["any single"]}; rcf: {totals["rcf"]}')
    print('rcf loses on: ' + (', '.join(f'{n} (decided by {"/".join(b)})' for n, b in losses)
                             or 'none'))


def main():
    ap = argparse.ArgumentParser()
    sub = ap.add_subparsers(dest='cmd', required=True)
    p = sub.add_parser('run')
    p.add_argument('--smtlib', required=True)
    p.add_argument('--work', required=True)
    p.add_argument('--names', required=True)
    p.add_argument('--out', required=True)
    p.add_argument('--timeout', type=int, default=900)
    p.add_argument('--jobs', type=int, default=12)
    p.set_defaults(fn=run)
    p = sub.add_parser('table')
    p.add_argument('runs')
    p.set_defaults(fn=table)
    args = ap.parse_args()
    args.fn(args)


if __name__ == '__main__':
    main()
