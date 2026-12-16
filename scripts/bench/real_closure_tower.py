#!/usr/bin/env python3
"""Retain the algebraic five-stage tower: clean/eager pairs and full-tower runs.

Schedule, fixed before collection:

1. Build `hexrealclosure_tower` at a clean commit and snapshot the binary.
2. Functional runs of both arms through stages 1 and 2, checked against the
   independent Z3 RCF oracle (`scripts/oracle/real_closure_tower.py`).
3. One lean-bench `compare` per prefix (stages 1 and 2), recording `allAgreed`.
4. Six trial-major trials. Each visits prefix 1 then prefix 2; within a prefix
   the clean (A) and eager (B) arms run adjacently, AB in even trials and BA in
   odd ones, each as one lean-bench fixed child with a 0.5 s inner target.
5. Full-tower functional runs of both arms (stages 1..5), each pinned to its own
   leased CPU and capped at `--cap` seconds. A capped run is a censored
   observation; its stderr records a marker for each stage whose isolation
   finished (`completed_stages` in the manifest lists those markers; a stage's
   later equation and generator checks may not have finished).

Every completed or failed command is retained. There is no rerun.
"""
from __future__ import annotations

import argparse
import ctypes
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import signal
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench import neutral  # noqa: E402

PREFIX = 'Hex.RealClosure.TowerMeasurements.'
TRIALS = 6
TARGET_INNER_NANOS = 500_000_000


def digest(path):
    with path.open('rb') as stream:
        return hashlib.file_digest(stream, 'sha256').hexdigest()


RUNNER = os.getpid()


def die_with_parent():
    # Linux PR_SET_PDEATHSIG = 1: the child gets SIGKILL if the runner dies,
    # whatever happens to the runner. The child also drops the runner's
    # blocked-signal mask.
    ctypes.CDLL(None, use_errno=True).prctl(1, signal.SIGKILL)
    if os.getppid() != RUNNER:
        os._exit(1)
    signal.pthread_sigmask(signal.SIG_UNBLOCK, STOP)


LIVE = []  # unreaped children; a child's PID (its process group) stays reserved until reaped
STOP = {signal.SIGTERM, signal.SIGINT}


def pause(seconds):
    """Sleep, ending the run if SIGTERM or SIGINT arrived.

    The runner keeps both signals blocked and accepts them only here, so no
    signal can interrupt launching, reaping or the final cleanup.
    """
    info = signal.sigtimedwait(STOP, seconds)
    if info is not None:
        raise SystemExit(128 + info.si_signo)


def exited(process):
    """Whether the child has exited, without reaping it."""
    return os.waitid(os.P_PID, process.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is not None


def reap(process):
    """Kill the child's process group, then reap the child.

    The child is still unreaped here, so its PID and process group cannot have
    been reused; workers it started are killed even after it exited.
    """
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    process.wait()
    LIVE.remove(process)
    return process.returncode


def kill_live():
    while LIVE:
        reap(LIVE[0])


def main():
    signal.pthread_sigmask(signal.SIG_BLOCK, STOP)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--oracle-python', type=Path, required=True)
    parser.add_argument('--cap', type=int, default=1800)
    args = parser.parse_args()
    destination = args.output.resolve()
    if destination == ROOT or ROOT in destination.parents:
        parser.error('retain evidence outside the frozen checkout')
    destination.mkdir(parents=True, exist_ok=False)
    os.chdir(ROOT)
    cpus = sorted(os.sched_getaffinity(0))
    if len(cpus) < 2:
        parser.error('lease at least two CPUs: one per full-tower arm')
    record = dict(schema=1, status='running', started_utc=datetime.now(timezone.utc).isoformat(),
                  host=neutral.host(), platform=platform.platform(), python=sys.version,
                  cpus=cpus, trials=TRIALS, target_inner_nanos=TARGET_INNER_NANOS,
                  full_tower_cap_seconds=args.cap,
                  schedule='trial-major; prefix 1 then 2; adjacent clean/eager, AB even trials, BA odd',
                  arms=dict(A='clean', B='eager'), commands=[], measurements=[],
                  reruns='one capture; every completed or failed command retained; no rerun')
    manifest = destination / 'manifest.json'

    def save():
        manifest.write_text(json.dumps(neutral.neutral(record), indent=2) + '\n')

    def run(argv, timeout=900, check=True, cpu=None, name=None):
        argv = list(map(str, argv))
        if cpu is not None:
            argv = ['taskset', '-c', str(cpu)] + argv
        index = len(record['commands'])
        stem = name or str(index)
        out, err = destination / f'{stem}.stdout', destination / f'{stem}.stderr'
        item = dict(argv=argv, stdout=out.name, stderr=err.name, load=list(os.getloadavg()),
                    started_utc=datetime.now(timezone.utc).isoformat())
        record['commands'].append(item)
        save()
        began = time.monotonic_ns()
        with out.open('w') as o, err.open('w') as e:
            process = subprocess.Popen(argv, stdout=o, stderr=e, start_new_session=True,
                                       preexec_fn=die_with_parent)
            LIVE.append(process)
            try:
                deadline = began + timeout * 1_000_000_000
                while not exited(process) and time.monotonic_ns() < deadline:
                    pause(0.02)
                censored = not exited(process)
                item['exit_code'] = reap(process)
                if censored:
                    item['censored'] = True
                pause(0)  # a stop request during a fast command still stops the run
            except BaseException:
                item['interrupted'] = True
                raise
            finally:
                item['elapsed_ns'] = time.monotonic_ns() - began
                save()
        if check and item['exit_code'] != 0:
            raise RuntimeError(f'command failed: {argv}')
        return out

    procs = []
    try:
        record['commit'] = run(['git', 'rev-parse', 'HEAD']).read_text().strip()
        if run(['git', 'status', '--porcelain']).read_text().strip():
            raise RuntimeError('measurement source is dirty')
        record['lean_version'] = run(['lake', 'env', 'lean', '--version']).read_text().strip()
        manifest_pins = json.loads((ROOT / 'lake-manifest.json').read_text())
        record['dependency_pins'] = {p['name']: p.get('rev') for p in manifest_pins['packages']}
        run(['lake', 'build', 'hexrealclosure_tower'], timeout=3600)
        snapshot = destination / 'hexrealclosure_tower'
        shutil.copy2(ROOT / '.lake/build/bin/hexrealclosure_tower', snapshot)
        record['executable_sha256'] = digest(snapshot)
        record['oracle_version'] = run([args.oracle_python, '-c',
            'import z3; print(z3.get_version_string())']).read_text().strip()
        main_cpu = cpus[0]
        functional = []
        for stages in (1, 2):
            for arm in ('clean', 'eager'):
                functional.append(run([snapshot, 'functional', arm, stages], cpu=main_cpu,
                                      name=f'functional-{arm}-{stages}'))
        record['fingerprints'] = {p.name: json.loads(p.read_text().splitlines()[-1])['fingerprint']
                                  for p in functional}
        if len(set(record['fingerprints'][f'functional-{a}-{s}.stdout'] for a in ('clean', 'eager')
                   for s in (2,))) != 1:
            raise RuntimeError('clean and eager prefix-2 outcomes differ')
        run([args.oracle_python, 'scripts/oracle/real_closure_tower.py', *functional,
             '--stages', '1', '--stages', '1', '--stages', '2', '--stages', '2'],
            name='oracle-prefix')
        hashes = {}
        for stages in (1, 2):
            export = destination / f'compare-{stages}.json'
            run([snapshot, 'compare', f'{PREFIX}clean{stages}', f'{PREFIX}eager{stages}',
                 '--export-file', export], cpu=main_cpu, timeout=1800, name=f'compare-{stages}')
            results = json.loads(export.read_text())['results']
            # Every repeat of both functions must have succeeded with one hash.
            if len(results) != 2 or any(
                    not r.get('hashes_agree') or r.get('budget_truncated')
                    or len(r['points']) != r['config']['repeats']
                    or any(pt['status'] != 'ok' or pt.get('error') is not None
                           or pt['result_hash'] != r['observed_hash'] for pt in r['points'])
                    for r in results):
                raise RuntimeError(f'compare at prefix {stages} has a failed or partial point')
            hashes[stages] = {r['function'].rsplit('.', 1)[1][:5]: r['observed_hash'] for r in results}
            if len(set(hashes[stages].values())) != 1:
                raise RuntimeError(f'compare diverged at prefix {stages}')
        record['compare_hashes'] = hashes
        for trial in range(TRIALS):
            order = ['A', 'B'] if trial % 2 == 0 else ['B', 'A']
            for stages in (1, 2):
                for arm in order:
                    label = record['arms'][arm]
                    name = f'{PREFIX}{label}{stages}'
                    load = list(os.getloadavg())
                    out = run([snapshot, '_child', '--bench', name, '--fixed',
                               '--min-total-nanos', TARGET_INNER_NANOS], cpu=main_cpu, check=False,
                              timeout=1800, name=f'trial{trial}-{label}{stages}')
                    rows = [json.loads(line) for line in out.read_text().splitlines()
                            if line.startswith('{')]
                    attempt = dict(trial=trial, stages=stages, arm=arm, order=''.join(order), load=load,
                                   exit_code=record['commands'][-1]['exit_code'], rows=rows)
                    record['measurements'].append(attempt)
                    save()
                    if attempt['exit_code'] != 0 or len(rows) != 1 or rows[0].get('status') != 'ok' \
                            or rows[0].get('result_hash') != hashes[stages][label]:
                        raise RuntimeError('measurement failed its outcome check')
        # Full tower: both arms concurrently, one leased CPU each.
        full = {}
        for arm, cpu in (('clean', cpus[0]), ('eager', cpus[1])):
            out = destination / f'full-{arm}.stdout'
            err = destination / f'full-{arm}.stderr'
            argv = ['taskset', '-c', str(cpu), str(snapshot), 'functional', arm, '5']
            item = dict(argv=argv, stdout=out.name, stderr=err.name, load=list(os.getloadavg()),
                        started_utc=datetime.now(timezone.utc).isoformat())
            record['commands'].append(item)
            o, e = out.open('w'), err.open('w')
            process = subprocess.Popen(argv, stdout=o, stderr=e, start_new_session=True,
                                       preexec_fn=die_with_parent)
            LIVE.append(process)
            procs.append((arm, item, process, time.monotonic_ns(), o, e))
        save()
        # Each arm has its own cap from its own start; completion is recorded
        # when it is first observed.
        pending = list(procs)
        while pending:
            for entry in list(pending):
                arm, item, process, began, o, e = entry
                done = exited(process)
                now = time.monotonic_ns()  # read after the check: the exit was seen by now
                if now - began >= args.cap * 1_000_000_000:
                    # Past the cap is censored, even if the exit is first seen now;
                    # an arm that exited by itself must still have succeeded.
                    code = reap(process)
                    # Killed by the cap only if it was still running at the check
                    # and SIGKILL ended it; any other exit was the arm's own (a
                    # crash or an out-of-memory kill) and must have succeeded.
                    killed = not done and code == -signal.SIGKILL
                    item.update(exit_code=code, censored=True, killed_at_cap=killed)
                    if not killed and code != 0:
                        raise RuntimeError(f'full-tower {arm} arm failed')
                elif done:
                    item['exit_code'] = reap(process)
                else:
                    continue
                item['elapsed_ns'] = now - began
                pending.remove(entry)
                o.flush(); e.flush()
                full[arm] = dict(censored=item.get('censored', False),
                                 completed_stages=[line.split()[1] for line in
                                                   (destination / item['stderr']).read_text().splitlines()
                                                   if line.startswith('STAGE ')])
                save()
            if pending:
                pause(0.05)
        record['full_tower'] = full
        finished = []
        for arm, item, *_ in procs:
            if full[arm]['censored']:
                continue
            path = destination / item['stdout']
            stages = [json.loads(line) for line in path.read_text().splitlines()
                      if line.startswith('{') and 'observation' in line]
            if item['exit_code'] != 0 or len(stages) != 5:
                raise RuntimeError(f'full-tower {arm} arm failed or is incomplete')
            finished.append(path)
        if len(finished) == 2 and len({json.loads(p.read_text().splitlines()[-1])['fingerprint']
                                       for p in finished}) != 1:
            raise RuntimeError('clean and eager full-tower outcomes differ')
        if finished:
            run([args.oracle_python, 'scripts/oracle/real_closure_tower.py', *finished,
                 *[a for _ in finished for a in ('--stages', '5')]],
                name='oracle-full')
        if run(['git', 'rev-parse', 'HEAD']).read_text().strip() != record['commit'] or \
                run(['git', 'status', '--porcelain']).read_text().strip():
            raise RuntimeError('source changed during measurement')
        pause(0)
        record['status'] = 'completed'
    except BaseException as error:
        record.update(status='failed', error=str(error))
        raise
    finally:
        kill_live()
        for *_, o, e in procs:
            o.close(); e.close()
        record['finished_utc'] = datetime.now(timezone.utc).isoformat()
        for path in destination.iterdir():
            if path.is_file() and path.suffix in ('.stdout', '.stderr', '.json') and path != manifest:
                neutral.neutral_file(path)
        record['artifacts'] = {p.name: digest(p) for p in sorted(destination.iterdir())
                               if p.is_file() and p != manifest}
        save()
        # A stop request that arrived before the manifest was written fails
        # the run; one arriving after this check comes after the run ended.
        stop = signal.sigtimedwait(STOP, 0)
        if stop is not None:
            if record.get('status') == 'completed':
                record.update(status='failed', error=f'stopped by signal {stop.si_signo}')
                save()
            raise SystemExit(128 + stop.si_signo)


if __name__ == '__main__':
    main()
