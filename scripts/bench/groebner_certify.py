#!/usr/bin/env python3
"""Measure certification stages separately on F4 corpus inputs.

For every input this runs `hexgroebner_certify`, which reports, as separately
timed stages, candidate production, traced F4, candidate-only witness
generation, candidate-guided traced F4, independent native replay and the
public checked APIs, together with certificate sizes. If an input's basis has
at most `--kernel-terms` terms, the literal certificate is also checked by the
Lean kernel: the time of `lean` on the emitted file minus the time of the same
file without the `decide +kernel` theorem.

Every completed sample is retained, with the pinned CPU and host load average
recorded before and after it. Wall-clock values are host-specific observations.
"""
import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile
import time


def load():
    return os.getloadavg()


def lean_nanos(root, path, timeout):
    start = time.monotonic_ns()
    result = subprocess.run(['lake', 'env', 'lean', str(path)], cwd=root,
                            capture_output=True, text=True, timeout=timeout)
    stop = time.monotonic_ns()
    return stop - start, result.returncode, (result.stdout + result.stderr)[-2000:]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('inputs', nargs='+', type=Path)
    parser.add_argument('--root', type=Path, default=Path(__file__).resolve().parents[2])
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--cpu', type=int, default=None, help='pin each run to this CPU')
    parser.add_argument('--timeout', type=int, default=900)
    parser.add_argument('--kernel-terms', type=int, default=0)
    parser.add_argument('--repeats', type=int, default=1)
    args = parser.parse_args()
    driver = args.root / '.lake' / 'build' / 'bin' / 'hexgroebner_certify'
    pin = ['taskset', '-c', str(args.cpu)] if args.cpu is not None else []
    with args.output.open('a') as out:
        for path in args.inputs:
            for repeat in range(args.repeats):
                record = {'input': path.name, 'repeat': repeat, 'cpu': args.cpu,
                          'loadBefore': load()}
                with tempfile.TemporaryDirectory() as work:
                    lean = Path(work) / 'Accepted.lean'
                    base = Path(work) / 'Baseline.lean'
                    command = pin + [str(driver), '--emit-lean', str(lean),
                                     '--emit-baseline', str(base), str(path)]
                    try:
                        result = subprocess.run(command, capture_output=True, text=True,
                                                timeout=args.timeout)
                    except subprocess.TimeoutExpired:
                        record.update(status='timeout', timeout=args.timeout)
                    else:
                        if result.returncode != 0:
                            record.update(status='failed', code=result.returncode,
                                          stderr=result.stderr[-2000:])
                        else:
                            record.update(status='ok', **json.loads(result.stdout))
                            if record['basisTerms'] <= args.kernel_terms:
                                try:
                                    full, code, log = lean_nanos(args.root, lean, args.timeout)
                                    empty, base_code, _ = lean_nanos(args.root, base, args.timeout)
                                    record.update(kernelFileNanos=full, kernelBaselineNanos=empty,
                                                  kernelNanos=full - empty,
                                                  kernelOk=code == 0 and base_code == 0,
                                                  certificateBytes=lean.stat().st_size)
                                    if code != 0:
                                        record['kernelLog'] = log
                                except subprocess.TimeoutExpired:
                                    record.update(kernelStatus='timeout')
                record['loadAfter'] = load()
                out.write(json.dumps(record) + '\n')
                out.flush()
                print(path.name, record.get('status'), flush=True)


if __name__ == '__main__':
    main()
