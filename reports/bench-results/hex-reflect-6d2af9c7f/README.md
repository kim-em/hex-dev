# HexReflect measurements at `6d2af9c7f`

One leased CPU of the shared build host (AMD EPYC 9R14), Lean 4.37.0-rc2.
Every completed run is retained.

| file | what | command, from the repository root |
|---|---|---|
| `run.jsonl`, `run.context.json` | the six `hexreflect_bench` registrations, before the conversion model was corrected to `n · 4 ^ n` and the deduplication fixture given duplicate keys (`../hex-reflect-64587c154/` is the scientific run) | `HEX_BENCH_HOST=shared-build-host python3 scripts/bench/reflect_sweep.py --output reports/bench-results/hex-reflect-6d2af9c7f/run.jsonl --outer-trials 4` |
| `dedup-rerun.jsonl`, `dedup-rerun.context.json` | the one unchanged rerun of the inconclusive `runDedupConditions` | the same, with `--targets Hex.ReflectBench.runDedupConditions` and `--output …/dedup-rerun.jsonl` |
| `normalize.jsonl`, `context-normalize.txt` | `normalize` against `normalizeM`, six adjacent `AB`/`BA` blocks per input, for the table in `HexReflect/SPEC/hex-reflect.md` §Budgets and declines | `lake lean reports/bench-results/hex-reflect-6d2af9c7f/Norm.lean` after `lake build HexReflect.Convert`, with `TMPDIR` a fresh directory |

`Norm.lean` is the `compare` part of `../hex-reflect-fd531344/Norm.lean` with six
blocks instead of five; `normalize.jsonl` there is the earlier five-block run.
The measured sources are those of `6d2af9c7f`; `normalize.jsonl` was recorded at
`a8af59e20`, which adds only this driver.
