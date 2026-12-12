"""Collect the registered monic-clean protocol through lean-bench."""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import time

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / 'scripts' / 'bench'))
from cpu_lease import cpu_lease
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from scripts.bench import neutral  # noqa: E402

STAGES = tuple(f'Depth{depth}.monic{steps}' for depth in (1, 2) for steps in (2, 4, 8, 16))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination', type=Path)
    args = parser.parse_args()
    destination = args.destination.resolve()
    destination.mkdir(parents=True, exist_ok=False)
    binary = REPO / '.lake/build/bin/hexrealclosure_nested_normalization'
    cpu, lease = cpu_lease()
    try:
        os.sched_setaffinity(0, {cpu})
        def git(*arguments: str) -> str:
            return subprocess.check_output(['git', *arguments], cwd=REPO, text=True).strip()
        if git('status', '--porcelain'):
            raise RuntimeError('protocol source must be committed before collection')
        metadata = {
            'source': git('rev-parse', 'HEAD'), 'host': neutral.host(),
            'platform': platform.platform(), 'cpu': cpu,
            'binary_sha256': hashlib.sha256(binary.read_bytes()).hexdigest(),
            'functional_fixture_sha256': hashlib.sha256((REPO /
                'conformance-fixtures/HexRealClosure/monic-normalization.jsonl').read_bytes()).hexdigest(),
            'lean_toolchain': (REPO / 'lean-toolchain').read_text().strip(),
            'lake_manifest': json.loads((REPO / 'lake-manifest.json').read_text()),
            'trial_major_order': list(STAGES), 'rounds': 6,
            'arguments': ['--repeats', '1', '--min-total-seconds', '0.5'],
            'started_utc': time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime()),
            'observations': [],
        }
        manifest = destination / 'metadata.json'
        manifest.write_text(json.dumps(neutral.neutral(metadata), indent=2) + '\n')
        for trial in range(6):
            for stage in STAGES:
                name = f'{trial:02d}-{stage}'
                export = destination / f'{name}.json'
                command = [str(binary), 'run', f'Hex.RealClosure.NestedNormalization.Measure.{stage}',
                           *metadata['arguments'], '--export-file', str(export)]
                observation = {'trial': trial, 'stage': stage,
                               'load_before': list(os.getloadavg()), 'command': command}
                with (destination / f'{name}.log').open('w') as log:
                    result = subprocess.run(command, cwd=REPO, stdout=log, stderr=subprocess.STDOUT,
                                            env={**os.environ, 'LEAN_ABORT_ON_PANIC': '1'})
                observation.update(exit_code=result.returncode, load_after=list(os.getloadavg()))
                # lean-bench records the hostname; keep the record neutral.
                for record in (export, destination / f'{name}.log'):
                    if record.exists():
                        neutral.neutral_file(record)
                metadata['observations'].append(observation)
                manifest.write_text(json.dumps(neutral.neutral(metadata), indent=2) + '\n')
                print(f'{name}: exit {result.returncode}', flush=True)
                if result.returncode:
                    raise RuntimeError(f'failed invocation retained: {name}')
        metadata['completed_utc'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
        manifest.write_text(json.dumps(neutral.neutral(metadata), indent=2) + '\n')
    finally:
        lease.close()


if __name__ == '__main__':
    main()
