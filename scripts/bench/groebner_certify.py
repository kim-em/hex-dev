#!/usr/bin/env python3
"""Measure certification stages separately on F4 corpus inputs.

For every input this runs `hexgroebner_certify`, which reports, as separately
timed stages, candidate production, traced F4, candidate-only witness
generation, candidate-guided traced F4, independent native replay and the
public checked APIs, together with certificate sizes. If an input's basis has
at most `--kernel-terms` terms, the literal certificate is also checked by the
Lean kernel: the time of `lean` on the emitted file minus the time of the same
file without the `decide +kernel` theorem.

The whole process, including the kernel checks, is pinned to one
automatically leased CPU (`scripts/bench/cpu_lease.py`) unless `--cpu` names
one. The two kernel files of a sample run in alternating order across repeats.
Every completed or timed-out sample is retained, with the pinned CPU, the arm
label, the kernel arm order and the host load average recorded before and after
it. `--driver` selects the binary, for adjacent before/after arms. Wall-clock
values are host-specific observations.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from scripts.bench.cpu_lease import cpu_lease
from scripts.bench.neutral import neutral


def load():
    return os.getloadavg()


def lean_nanos(root, path, timeout):
    start = time.monotonic_ns()
    result = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=root,
                            capture_output=True, text=True, timeout=timeout)
    stop = time.monotonic_ns()
    return stop - start, result.returncode, (result.stdout + result.stderr)[-2000:]


def stages(stderr):
    """Stage durations the driver reported before it was stopped."""
    if isinstance(stderr, bytes):
        stderr = stderr.decode(errors='replace')
    result = {}
    for line in (stderr or '').splitlines():
        parts = line.split()
        if len(parts) == 3 and parts[0] == 'stage':
            result[parts[1] + 'Nanos'] = int(parts[2])
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', nargs='+', type=Path)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--cpu', type=int, default=None,
                        help='pin to this CPU instead of an automatically leased one')
    parser.add_argument('--timeout', type=int, default=900)
    parser.add_argument('--kernel-terms', type=int, default=0)
    parser.add_argument('--repeats', type=int, default=1)
    parser.add_argument('--driver', type=Path, default=None,
                        help='driver binary (default: the built hexgroebner_certify)')
    parser.add_argument('--label', default=None, help='arm label recorded with every sample')
    args = parser.parse_args()
    driver = args.driver or args.root / '.lake' / 'build' / 'bin' / 'hexgroebner_certify'
    cpu, lease = cpu_lease(args.cpu)
    os.sched_setaffinity(0, {cpu})
    with args.output.open('a') as out:
        for path in args.inputs:
            for repeat in range(args.repeats):
                record = {'input': path.name, 'repeat': repeat, 'cpu': cpu, 'label': args.label,
                          'affinity': sorted(os.sched_getaffinity(0)), 'loadBefore': load()}
                with tempfile.TemporaryDirectory() as work:
                    lean = Path(work) / 'Accepted.lean'
                    base = Path(work) / 'Baseline.lean'
                    command = [str(driver)]
                    if args.kernel_terms > 0:
                        command += ['--emit-lean', str(lean), '--emit-baseline', str(base),
                                    '--emit-max-terms', str(args.kernel_terms)]
                    command.append(str(path))
                    try:
                        result = subprocess.run(command, capture_output=True, text=True,
                                                timeout=args.timeout)
                    except subprocess.TimeoutExpired as e:
                        record.update(status='timeout', timeout=args.timeout,
                                      stages=stages(e.stderr))
                    else:
                        if result.returncode != 0:
                            record.update(status='failed', code=result.returncode,
                                          stderr=result.stderr[-2000:])
                        else:
                            record.update(status='ok', **json.loads(result.stdout))
                            if record.get('emitted'):
                                try:
                                    # Alternate the arm order across repeats.
                                    if repeat % 2 == 0:
                                        record['kernelOrder'] = 'full,baseline'
                                        full, code, log = lean_nanos(args.root, lean, args.timeout)
                                        empty, base_code, _ = lean_nanos(args.root, base, args.timeout)
                                    else:
                                        record['kernelOrder'] = 'baseline,full'
                                        empty, base_code, _ = lean_nanos(args.root, base, args.timeout)
                                        full, code, log = lean_nanos(args.root, lean, args.timeout)
                                    record.update(kernelFileNanos=full, kernelBaselineNanos=empty,
                                                  kernelNanos=full - empty,
                                                  kernelOk=code == 0 and base_code == 0,
                                                  certificateBytes=lean.stat().st_size)
                                    if code != 0:
                                        record['kernelLog'] = log
                                except subprocess.TimeoutExpired:
                                    record.update(kernelStatus='timeout')
                record['loadAfter'] = load()
                out.write(json.dumps(neutral(record)) + '\n')
                out.flush()
                print(path.name, record.get('status'), flush=True)


if __name__ == '__main__':
    main()
