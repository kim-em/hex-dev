#!/usr/bin/env python3
"""Paired generic versus `RationalFn Rat` base for the `ℚ(ε)` towers.

Before and After are frozen copies of `hexrealclosure_tower` and
`hexrealclosure_nested_normalization`, built at two commits that differ in the
field instance of the `ℚ(ε)` base: Before builds it with `Context.infinitesimal`
over the generic `RationalFn` field, and After with `Context.infinitesimalRat`,
whose field operations use the modular `ℤ[x]` gcd. Every stored value,
defining polynomial and selected root is the same in both arms.

Schedule, fixed before collection, all on one leased CPU:

1. Five-stage prefix. Six trial-major trials over the fixed registrations
   `clean1`, `eager1`, `clean2`, `eager2`. Within a trial each registration
   runs Before and After adjacently, AB in even trials and BA in odd ones,
   each as one lean-bench fixed child (`run --repeats 1`) with a 0.5 s floor.
2. Nested points (`tower <family> <d> <m> <workload> <arm> plain nocert`).
   For each point and storage arm, an AB pair, then a BA pair, each run a
   fresh process killed at `--cap` seconds. If a run of the first pair is
   censored, its partner still runs and the second pair is not run.
3. Full tower (`functional <arm> 5`), one run per base and storage arm,
   Before then After for clean and After then Before for eager, each killed
   at `--cap` seconds. A censored run's stderr lists a `STAGE` marker for
   each stage whose isolation finished.

Every completed or censored command is retained, with its exit status, wall
time, peak resident memory (`ru_maxrss`) and the load average before it.
There is no rerun.
"""
from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import signal
import statistics
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench import neutral  # noqa: E402
from scripts.bench.cpu_lease import cpu_lease  # noqa: E402

TOWER = 'hexrealclosure_tower'
NESTED = 'hexrealclosure_nested_normalization'
PREFIX = 'Hex.RealClosure.TowerMeasurements.'
PREFIX_TARGETS = ['clean1', 'eager1', 'clean2', 'eager2']
TRIALS = 6
FLOOR = '0.5'
POINTS = [('t1', 'inv', 2, 16), ('t1', 'inv', 3, 4), ('t1', 'run', 5, 16),
          ('t2', 'run', 4, 16), ('t2', 'inv', 2, 16)]
ARMS = ('Before', 'After')


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def capped(argv: list[str], stdout: Path, stderr: Path, cap: int) -> dict:
    """Run one process group, killing it at `cap` seconds; report its rusage."""
    load = os.getloadavg()
    start = time.monotonic()
    with stdout.open('w') as out, stderr.open('w') as err:
        process = subprocess.Popen(argv, cwd=ROOT, stdout=out, stderr=err, start_new_session=True)
        censored = False
        while True:
            pid, status, usage = os.wait4(process.pid, os.WNOHANG)
            if pid:
                break
            if time.monotonic() - start >= cap:
                os.killpg(process.pid, signal.SIGKILL)
                _, status, usage = os.wait4(process.pid, 0)
                censored = True
                break
            time.sleep(0.05)
    process.returncode = os.waitstatus_to_exitcode(status)
    return dict(argv=argv, stdout=stdout.name, stderr=stderr.name, exit_code=process.returncode,
                censored=censored, elapsed_seconds=time.monotonic() - start,
                peak_rss_kib=usage.ru_maxrss, load_before=load)


def prefix_ms(path: Path) -> float | None:
    rows = json.loads(path.read_text())['results']
    row = rows[0]
    points = row['points']
    if (row['kind'] != 'fixed' or len(points) != 1 or points[0]['status'] != 'ok'
            or row['expected_hash_check']['status'] != 'match'):
        return None
    return points[0]['total_nanos'] / points[0]['inner_repeats'] / 1e6


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument('--before', type=Path, required=True, help='directory of frozen Before executables')
    parser.add_argument('--after', type=Path, required=True, help='directory of frozen After executables')
    parser.add_argument('--before-commit', required=True)
    parser.add_argument('--after-commit', required=True)
    parser.add_argument('--cap', type=int, default=900)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    exes = {arm: {name: (directory / name).resolve() for name in (TOWER, NESTED)}
            for arm, directory in (('Before', args.before), ('After', args.after))}
    hashes = {arm: {name: digest(path) for name, path in paths.items()} for arm, paths in exes.items()}
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    cpu, _lease = cpu_lease()
    os.sched_setaffinity(0, {cpu})
    manifest = dict(status='running', commits={'Before': args.before_commit, 'After': args.after_commit},
                    executables={arm: {name: {'sha256': h} for name, h in hs.items()}
                                 for arm, hs in hashes.items()},
                    cap_seconds=args.cap, cpu=cpu, host=neutral.host(),
                    start=datetime.datetime.now(datetime.timezone.utc).isoformat(),
                    prefix=[], nested=[], tower=[])

    def save() -> None:
        (output / 'manifest.json').write_text(json.dumps(neutral.neutral(manifest), indent=2) + '\n')

    def relative(entry: dict) -> dict:
        entry['argv'] = [Path(a).name if a.startswith('/') else a for a in entry['argv']]
        return entry

    save()
    try:
        for trial in range(TRIALS):
            order = ARMS if trial % 2 == 0 else ARMS[::-1]
            for target in PREFIX_TARGETS:
                for arm in order:
                    label = f'prefix-{target}-{trial}-{arm}'
                    export = output / f'{label}.json'
                    entry = capped([str(exes[arm][TOWER]), 'run', PREFIX + target, '--repeats', '1',
                                    '--min-total-seconds', FLOOR, '--export-file', str(export)],
                                   output / f'{label}.stdout', output / f'{label}.stderr', args.cap)
                    entry.update(target=target, trial=trial, arm=arm, export=export.name)
                    if entry['exit_code'] == 0 and export.exists():
                        entry['per_call_ms'] = prefix_ms(export)
                    manifest['prefix'].append(relative(entry))
                    save()
        for family, workload, depth, steps in POINTS:
            for storage in ('clean', 'eager'):
                for pair, order in enumerate((ARMS, ARMS[::-1])):
                    if pair == 1 and any(e['censored'] for e in manifest['nested']
                                         if e['point'] == [family, workload, depth, steps]
                                         and e['storage'] == storage):
                        break
                    for arm in order:
                        label = f'{family}-{workload}-d{depth}-m{steps}-{storage}-{pair}-{arm}'
                        entry = capped([str(exes[arm][NESTED]), 'tower', family, str(depth), str(steps),
                                        workload, storage, 'plain', 'nocert'],
                                       output / f'{label}.stdout', output / f'{label}.stderr', args.cap)
                        entry.update(point=[family, workload, depth, steps], storage=storage,
                                     pair=pair, arm=arm)
                        if entry['exit_code'] == 0:
                            entry['record'] = json.loads(
                                (output / f'{label}.stdout').read_text().strip().splitlines()[-1])
                        manifest['nested'].append(relative(entry))
                        save()
        for storage, order in (('clean', ARMS), ('eager', ARMS[::-1])):
            for arm in order:
                label = f'tower-{storage}-{arm}'
                entry = capped([str(exes[arm][TOWER]), 'functional', storage, '5'],
                               output / f'{label}.stdout', output / f'{label}.stderr', args.cap)
                entry.update(storage=storage, arm=arm, completed_stages=[
                    line.split()[1] for line in (output / f'{label}.stderr').read_text().splitlines()
                    if line.startswith('STAGE ')])
                manifest['tower'].append(relative(entry))
                save()
        manifest['summary'] = summarize(manifest)
        manifest['status'] = 'completed'
    except BaseException as error:
        manifest.update(status='failed', error=str(error))
        raise
    finally:
        manifest['end'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
        manifest['executables_unchanged'] = all(
            digest(path) == hashes[arm][name] for arm, paths in exes.items() for name, path in paths.items())
        save()


def summarize(manifest: dict) -> dict:
    """Medians per arm, paired After/Before ratios, and cross-arm result agreement."""
    prefix = {}
    for target in PREFIX_TARGETS:
        times = {arm: {e['trial']: e['per_call_ms'] for e in manifest['prefix']
                       if e['target'] == target and e['arm'] == arm and e.get('per_call_ms') is not None}
                 for arm in ARMS}
        paired = sorted(set(times['Before']) & set(times['After']))
        ratios = [times['After'][t] / times['Before'][t] for t in paired]
        prefix[target] = dict(pairs=len(paired),
                              before_median_ms=statistics.median(times['Before'].values()) if times['Before'] else None,
                              after_median_ms=statistics.median(times['After'].values()) if times['After'] else None,
                              paired_ratio_median=statistics.median(ratios) if ratios else None,
                              paired_ratio_min=min(ratios, default=None),
                              paired_ratio_max=max(ratios, default=None))
    nested = []
    for family, workload, depth, steps in POINTS:
        for storage in ('clean', 'eager'):
            runs = [e for e in manifest['nested']
                    if e['point'] == [family, workload, depth, steps] and e['storage'] == storage]
            done = {arm: [e['record'] for e in runs if e['arm'] == arm and 'record' in e] for arm in ARMS}
            results = {(r['normal_hash'], r['sign']) for arm in ARMS for r in done[arm]}
            ms = {arm: [r['run_ns'] / 1e6 for r in done[arm]] for arm in ARMS}
            pairs = sorted({e['pair'] for e in runs})
            ratios = []
            for pair in pairs:
                both = {e['arm']: e for e in runs if e['pair'] == pair and 'record' in e}
                if len(both) == 2:
                    ratios.append(both['After']['record']['run_ns'] / both['Before']['record']['run_ns'])
            nested.append(dict(point=[family, workload, depth, steps], storage=storage,
                               runs=len(runs), censored={arm: sum(e['censored'] for e in runs if e['arm'] == arm)
                                                         for arm in ARMS},
                               before_median_ms=statistics.median(ms['Before']) if ms['Before'] else None,
                               after_median_ms=statistics.median(ms['After']) if ms['After'] else None,
                               paired_ratios=ratios, results_agree=len(results) <= 1,
                               peak_rss_kib=max((e['peak_rss_kib'] for e in runs), default=None)))
    return dict(prefix=prefix, nested=nested)


if __name__ == '__main__':
    main()
