Kernel timing of `Kernel.atomPolys` before (arm A, main) and after (arm B) the accumulator form.

- `L<N>.lean`: a left-deep conjunction of `N` atoms; `R<N>.lean`: right-deep. Each checks
  `(Kernel.atomPolys φ).length == N` by `decide +kernel`.
- `left-and-corpus.jsonl`: `L*` plus `conformance/HexCoverings/KernelModels.lean` and
  `KernelRefutations.lean`, order AB then BA; `right.jsonl`: `R*`, AB then BA.
- `type_checking` is the profiler's kernel time. `ktime.sh` leases one CPU in 96-191, pins only
  the measured `lake lean` run, and records the load before and after each run.
- At `L2048` arm A fails with `(kernel) deep recursion detected`.
