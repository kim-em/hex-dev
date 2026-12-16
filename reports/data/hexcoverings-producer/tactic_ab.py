#!/usr/bin/env python3
"""Paired tactic A/B runs (`--tacA`/`--tacB`, default `cad`): each instance on one leased CPU, arms back to back, AB on even
instances and BA on odd ones. Every completed run is appended to --out."""
import argparse, signal, concurrent.futures as cf, fcntl, json, os, re, subprocess, threading, time
from pathlib import Path
DATA = Path(os.environ.get('TACTIC_GOALS', Path(__file__).resolve().parent / 'tactic-goals'))
HEADER = 'import HexRealTactic\nopen Classical\n'
FALSE = ('cad: the goal is false', 'cad: the stated answer disagrees', 'nra: the goal is false')

import queue
# Under hexr the job already holds its cores; hand them out one per worker.
_POOL = None
if os.environ.get('HEXR_CPUS'):
    _POOL = queue.Queue()
    for _c in os.environ['HEXR_CPUS'].split(','): _POOL.put(int(_c))
def lease():
    if _POOL is not None:
        c = _POOL.get()
        class _R:
            def close(self): _POOL.put(c)
        return c, _R()
    return _lease_flock()

def _lease_flock():
    for cpu in sorted(os.sched_getaffinity(0))[::-1]:
        f = open(f'/tmp/hex-bench-cpu-{cpu}.lock', 'a')
        try:
            fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB); return cpu, f
        except BlockingIOError:
            f.close()
    raise RuntimeError('no CPU')

def run(tree, arm, prop, cases, cpu, timeout, work, tac='cad'):
    src = work / f'{prop.stem}.{arm}.lean'
    body = ''.join(f'theorem case{i} : {c} := by {tac}\n#print "rt-case {i}"\n' for i, c in enumerate(cases))
    trace = ''
    src.write_text(HEADER + trace + body)
    tree = Path(tree).resolve()
    setup = tree / '.lake/build/ir/HexRealTactic/Tests.setup.json'
    t0 = time.monotonic()
    p = subprocess.Popen(['taskset', '-c', str(cpu), 'lake', 'env', 'lean', '--setup', str(setup), str(src)],
                         cwd=tree, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
                         start_new_session=True)
    try:
        out, _ = p.communicate(timeout=timeout); to = False
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        out, _ = p.communicate(); to = True
    wall = time.monotonic() - t0
    done = set(int(m) for m in re.findall(r'^rt-case (\d+)', out, re.M))
    errs = re.findall(r': error: (.*)', out)
    ops = re.findall(r'\[cad\] certified under Hex\.CAD\.Operator\.(\w+)', out)
    if to: outcome = 'timeout'
    elif errs and any(f in e for e in errs for f in FALSE): outcome = 'false'
    elif errs: outcome = 'declined'
    elif len(done) == len(cases): outcome = 'proved'
    else: outcome = 'crash'
    return {'arm': arm, 'outcome': outcome, 'wall': round(wall, 2), 'ops': ops,
            'err': (errs[0][:200] if errs else '')}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--A', required=True); ap.add_argument('--B', required=True)
    ap.add_argument('--names', required=True); ap.add_argument('--out', required=True)
    ap.add_argument('--jobs', type=int, default=10); ap.add_argument('--timeout', type=int, default=180)
    ap.add_argument('--trial', type=int, default=0)
    ap.add_argument('--tacA', default='cad'); ap.add_argument('--tacB', default='cad')
    a = ap.parse_args()
    work = Path(a.out).resolve().with_suffix('.work'); work.mkdir(exist_ok=True)
    names = Path(a.names).read_text().split()
    lock = threading.Lock()
    def job(i, name):
        prop = DATA / name
        cases = [l for l in prop.read_text().splitlines() if l.strip()]
        cpu, lf = lease()
        try:
            order = 'AB' if (i + a.trial) % 2 == 0 else 'BA'
            res = []
            for arm in order:
                r = run(a.A if arm == 'A' else a.B, arm, prop, cases, cpu, a.timeout, work,
                        a.tacA if arm == 'A' else a.tacB)
                r.update(name=name, order=order, cpu=cpu, trial=a.trial, load=os.getloadavg()[0])
                res.append(r)
                with lock, open(a.out, 'a') as f: f.write(json.dumps(r) + '\n')
            return res
        finally:
            lf.close()
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        list(ex.map(lambda t: job(*t), enumerate(names)))

if __name__ == '__main__':
    main()
