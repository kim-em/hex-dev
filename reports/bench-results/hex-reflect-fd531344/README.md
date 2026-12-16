# HexReflect SPEC measurements

Raw data behind the measured figures in `HexReflect/SPEC/hex-reflect.md`,
"Budgets and declines". One JSON object per line; every completed run is
retained.

- Commit: `638573b28` (drivers on main `fd531344a`); the normalize/normalizeM
  rows were re-run at `1b3d672e3`, which only fixes a JSON field in `Norm.lean`.
- Host: the shared build host, one CPU leased with `hexr run NAME -c 1`
  (NUMA node 1, AMD EPYC 9R14), Lean 4.37.0-rc2. The leased core of each run
  is in its `context-*.txt` and `cpus` fields.
- Build `HexRealTactic` first (`lake build HexReflect.Convert HexRealTactic`).

| file | driver | command, from the repository root |
|---|---|---|
| `normalize.jsonl` | `Norm.lean` | `lake lean reports/bench-results/hex-reflect-fd531344/Norm.lean` |
| `product.jsonl`, `product-rerun.jsonl` | `Prod.lean` | `lake lean reports/bench-results/hex-reflect-fd531344/Prod.lean` |
| `kernel-fold.jsonl`, `kernel-fold-rerun.jsonl` | `kernel_fold.sh` | `reports/bench-results/hex-reflect-fd531344/kernel_fold.sh OUT.jsonl` |
| `coefficient-bits-guarded.jsonl` | `coefficient_bits.sh` | `reports/bench-results/hex-reflect-fd531344/coefficient_bits.sh guarded 3 OUT.jsonl` |
| `coefficient-bits-unguarded.jsonl` | `coefficient_bits.sh` | the same with `unguarded`, after `git apply unguarded.patch` and a rebuild of `HexRealTactic` |

`run.sh guarded` and `run.sh unguarded` run each arm in full. The `-rerun`
files are the one unchanged rerun allowed after an inconclusive result
(`context-rerun.txt`); the SPEC reports both runs.

- `normalize.jsonl`: `compare` rows give one timing per arm, trial and order
  (`AB`/`BA`); `stop` rows the wall time until `normalizeM` stops at
  `maxHeartbeats` (in thousands); `depth` rows the two deep inputs.
- `product*.jsonl`: per `p * q`, the factors' and product's size, time and
  heartbeats under `normalizeM`, the longest gap between two polls, core's
  single `normalize` call, and the outcome and time at `maxHeartbeats` 200000.
- `kernel-fold*.jsonl`: wall time, exit, first error and peak resident memory
  (`/usr/bin/time` `%M`, KiB) of `decide +kernel` on the fold, by `maxHeartbeats`,
  capped at 900 s.
- `coefficient-bits-*.jsonl`: wall time of the whole file, exit and first
  error of `rcf` under `maxHeartbeats 1000` on G1/G2 by `log2_bits` of
  `c = 3 ^ exponent`, and the import-only `control`.
