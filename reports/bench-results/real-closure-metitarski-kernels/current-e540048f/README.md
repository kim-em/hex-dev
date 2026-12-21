# MetiTarski native run at e540048f0a

One run of `hexrealclosure_phase4 metitarski native`, measured at `e540048f0a`
and built with `lake build hexrealclosure_phase4` (executable SHA-256 in
[executable.sha256](executable.sha256)), pinned to the CPU chosen by
`scripts/bench/idle_core.py` and run under
`systemd-run --user --scope -p MemoryMax=32G -p MemorySwapMax=0` through
[sample.sh](sample.sh), which samples the process with `eu-stack` every 20 ms
after a 0.2 s start delay. [first-native.meta](first-native.meta) records
the CPU, load and exit status.

| Stage | This run | Functional runs at `b2cea573`–`7b633059` |
| --- | ---: | ---: |
| First isolation (3 roots) | 25.3 ms | 4.94–6.51 s |
| Second construction | 5.2 ms | 3.7–4.0 ms |
| Second isolation (1 root) | 62.3 ms | 149–160 ms |

The workload is the same as in the functional runs. The degree-15 coefficient
list in `bench/HexRealClosure/Phase4.lean` is identical at `7b633059` and
`e540048f0a`; between them that file gains a module docstring and the
separate `metitarski scaling` and `metitarski counts` entry points, and the
`metitarski native` path is unchanged. Apart from elapsed times, the output
matches each of the three five-row native runs (`flushed-native-d84e506`,
`build-bound-native-91bcb67` and
[snapshot-native-7b63305](../../real-closure-phase4-functional/snapshot-native-7b63305/stdout.jsonl))
line for line: 3 first-stage roots, the selected root's interval
`(-1875/2048, -1875/4096)` with `checked: true`, a degree-3 second stage,
1 second-stage root, and `checked: true` with first context depth 1. The
earliest `native` run at `b2cea573` has three rows and does not record the
selection and construction rows.

No stack was sampled. The sampler starts after a 0.2 s delay, and a process
that exits before the first 20 ms sample after that delay leaves no sample,
so this run gives no current attribution of first-stage cost to sorting or
to any other route. It establishes only that the seconds-scale first-stage
cost recorded in the functional runs and the
[first-stage profile](../README.md) is absent on this invocation: first
isolation took 25.3 ms against 4.94–6.51 s. It does not attribute the change
to any commit. It is a disposition check, not a timing study.
