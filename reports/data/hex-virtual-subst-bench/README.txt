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
run4-{checkRefuteChain,proveForallChain}.{jsonl,log,context.json}   run 4 after their model
                            correction to k, commit b7439300d5
run4-denseAfterElim.*       run 4, the full schedule of the control, commit 34d766acd8
run5-{refuteProduced,residualRefusal}.*   run 5, commit fbc2ca7d91
                            The first run 5 invocation also named denseAfterElim, but the
                            driver's output was piped into `head -0`, which ended the driver
                            after refuteProduced; residualRefusal then ran alone. denseAfterElim
                            was not rerun: its only full run is run 4.
run6-{decideCert,decideCertified}.*, run6-compare-decide.{jsonl,log}, run6-compare.txt
                            run 6, the decide ladders and compare group after #12425's
                            order-keeping simplify, commit 47f821e039 (this branch stacked on
                            #12425's commits over main cfc9c99647)
run7-decideCertified.*      run 7, decideCertified after its model correction to k³ log k, on
                            460b2c5ea5 with that correction not yet committed (context
                            dirty_tracked true; its source SHA-256 match the commit that adds it)
dense-replay/               the denseReplay attribution at k = 256: run_pair.sh (r*, commit
                            46d42ebae3) and run_arms.sh (c*, with denseAfterElim, commit
                            57a8ea2064), runs.txt and the exports and console logs
redlog/                     descriptive Redlog timings: run_redlog.py, the REDUCE input of each
                            instance (<ladder>-<k>.red), its gzipped console output (.out.gz) and
                            results.jsonl (CPU time inside REDUCE, wall time, answer atoms, exit; status `quantified`
                            would mark an answer still carrying a quantifier, added after both
                            passes, none of whose answers does);
                            run-a/ is the first pass, whose parser missed the timing line, with
                            its rows reparsed from the kept outputs. REDUCE CSL revision 7327
                            (snapshot 2026-03-08, built by scripts/oracle/setup_virtual_subst_redlog.sh),
                            Redlog revision 7176, `rlset ofsf` with default switches; the call is
                            `hexr := rlqe(<sentence>)` between two `lisp time()` reads, timeout 60 s.
profiles/                   user-space profiles (`perf record -e cpu-clock:u`, `perf report --sort symbol`)
                            of single-rung invocations, pinned, in a 32G scope: qeChain at 16
                            and 64, psatzSolve at 256 (one slow and three fast single trials),
                            dense at 64 and 256, bitsNormalize at 1024; whole process, child
                            spawns and start-up included
probes/                     scratch programs of the SPEC axis counts, the eager and lazy
                            feasibility-test counts of produceRefuteChain (Feas), the replay path and the
                            work counts of six run 1 dispositions (Disp), as
                            .lean.txt (not built), with their outputs; run with `lake env lean`
                            against the modules at the commits the report names
run2-compare-{decide,refute}.{jsonl,log}, run2-compare.txt   compare groups, commit 1fc052c9dd
abba/                       paired AB/BA measurement of #12321: run_ab.sh, runs.txt and the
                            eight exports r<round>-<arm>-<group>.json

The host is recorded as dev-desktop. In abba/ the exports' host field was replaced by that
placeholder after the run; the console copies of that measurement were not kept because they
name the host.
