# HexReflect measurements at `64587c154`

The scientific run of `reports/hex-reflect-performance.md`: one leased CPU of
the shared build host (AMD EPYC 9R14), Lean 4.37.0-rc2. Every completed run is
retained.

| file | what | command, from the repository root |
|---|---|---|
| `run.jsonl`, `run.context.json` | the six `hexreflect_bench` registrations | `HEX_BENCH_HOST=shared-build-host python3 scripts/bench/reflect_sweep.py --output reports/bench-results/hex-reflect-64587c154/run.jsonl --outer-trials 4` |
| `char3-rerun.jsonl`, `char3-rerun.context.json` | the one unchanged rerun of the inconclusive `runConvertChar3` | the same, with `--targets Hex.ReflectBench.runConvertChar3` and `--output …/char3-rerun.jsonl` |
