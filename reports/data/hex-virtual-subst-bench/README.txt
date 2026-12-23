HexVirtualSubst Phase 4 measurements; see reports/hex-virtual-subst-performance.md.

run.sh                      run driver (one CPU per measured process, from
                            scripts/bench/idle_core.py; 32G scope). Runs 1 and 2 used it with
                            four concurrent workers, so up to four pinned measurements ran at
                            once; it now runs one measurement at a time, as do all later runs.
run1-<name>.{jsonl,log,context.json}   run 1, all 53 registrations, commit 39b8206b72
run2-<name>.{jsonl,log,context.json}   run 2 after the model correction, commit 1fc052c9dd
run3-rootsHash.{jsonl,log,context.json}   run 3, the rootsHash same-work control, commit 1679b63823
run3-{bits,arity,dense}{Normalize,Replay}.{jsonl,log,context.json}   run 3, the arithmetic
                            axis, commit 46d42ebae3
dense-replay/               the denseReplay attribution at k = 256: run_pair.sh (r*, commit
                            46d42ebae3) and run_arms.sh (c*, with denseAfterElim, commit
                            57a8ea2064), runs.txt and the exports and console logs
probes/                     scratch programs of the SPEC axis counts and the replay path, as
                            .lean.txt (not built), with their outputs; run with `lake env lean`
                            against the modules at the commits the report names
run2-compare-{decide,refute}.{jsonl,log}, run2-compare.txt   compare groups, commit 1fc052c9dd
abba/                       paired AB/BA measurement of #12321: run_ab.sh, runs.txt and the
                            eight exports r<round>-<arm>-<group>.json

The host is recorded as dev-desktop. In abba/ the exports' host field was replaced by that
placeholder after the run; the console copies of that measurement were not kept because they
name the host.
