# Paired `algebraic2`–`algebraic4` timings, `counts3` source against current

Six-trial paired captures of the `child` and `complete` stages of
`algebraic2`, `algebraic3` and `algebraic4`, one capture per case, collected
by

```bash
python3 scripts/bench/real_closure_paired.py --before $DEST/before --after $DEST/after \
  --before-commit a78a83588d91595e5a786ebe3009f39e3a2718a3 \
  --after-commit 597939e900dad512e923187526e6b9e8c9f293d0 --trials 6 --output $DEST/algebraic<k> \
  Hex.RealClosure.Tables.algebraic<k>.child Hex.RealClosure.Tables.algebraic<k>.complete
```

under `systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0`. Each
capture leases one CPU and pins to it, runs the two arms adjacently and
alternates `AB`/`BA` between trials; `metadata.json` records the CPU, host
load, executable SHA-256 and every run, and each run keeps its lean-bench
export and log.

The Before arm is `hexrealclosure_tables` built from `a78a83588d`, the source
of the `counts3` capture, on `leanprover/lean4:v4.35.0-rc3`; the After arm is
built from `597939e900` on `leanprover/lean4:v4.37.0`. The arms differ in
toolchain v4.35.0-rc3 → v4.37.0 as well as source. The Before arm's lean-bench
does not read `LEAN_BENCH_HOST`, so its exports' host names were replaced by
the neutral label after collection. Every export's `git_commit` is
`597939e900`, in both arms, because lean-bench records the HEAD of the working
directory the runner is started from, not the source an executable was built
from; the build sources are `metadata.json`'s `commits.Before` and
`commits.After`, and the executables are identified by their SHA-256 in `executables`.

`aborted-algebraic2/` is a first `algebraic2` capture stopped after 15 runs
because its `--before-commit` was mistyped (`a78a83588d4`); its executables
are the same. It is retained and not used in the results.

The results are in the
[Phase-4 report](../../../real-closure-phase4.md#changes-from-the-earlier-counter-captures).
