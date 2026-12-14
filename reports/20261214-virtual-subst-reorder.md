# Ranked elimination within a quantifier block

`Kernel.qe` eliminates each block of like quantifiers in ranked order: a
coordinate with a Gauss pivot first, then the least degree, then the innermost
source binder. It attempts only candidates whose predicted output fits the
budget, and a step declines as soon as the output built so far exceeds the
budget. The tactic retries in the reified order when the ranked order does not
finish ([SPEC](https://github.com/kim-em/hex-dev/blob/631fd69901eef0f831bef6db9c28adcab0646e8f/SPEC/Libraries/hex-virtual-subst.md#composition-and-tactic-surface)).
This report measures what that decides end to end, against `main` and against
the Gauss pivots of #11289.

## End-to-end coverage

`scripts/bench/virtual_subst_coverage.py e2e` runs the tactic itself,
`by virtual_subst`, on every case of every instance of the coverings sweep
(343 instances). The `rcf` hand-off of a one-binder residual is run and its
certificate replayed, not counted.

- **Classification.** A case is proved when its theorem elaborates and the
  kernel accepts it, false when the tactic reports a false closed verdict, and
  otherwise declined or timed out.
- **Decided.** An unsat instance is decided when every case is proved; a sat
  instance is decided when a case is reported false.
- **Runs.** The three checkouts ran concurrently on the shared host, six
  instances at a time each, with a 900 s timeout per instance.
- **Checkouts.** `main` at 318e0d5bc, `gauss` at #11289's head 538655767, and
  `reorder` at this change.

Over the 291 instances with cases in every run:

| checkout | unsat decided (of 83) | sat decided (of 208) |
|---|---|---|
| `main` | 56 | 169 |
| `gauss` | 59 | 169 |
| `reorder` | 66 | 172 |

Every instance decided by an earlier checkout is decided by the later ones.
No case contradicts the instance's recorded status.

`gauss` gains three unsat instances over `main`: `zankl/gen-17` through `rcf`,
and the two `hycomp/simple_ballistics_reach.01` instances outright. This
matches the estimate in
[the Gauss report](20261213-virtual-subst-gauss.md).

`reorder` gains over `gauss`:

- **Unsat.** The six `hycomp/etcs_braking_2.01` encodings, whose pivots are
  outer coordinates of their blocks. Also `random2-3`, which timed out in the
  reified order and is proved in 6 s.
- **Sat.** `zankl/gen-07`, `gen-08` and `gen-18`, refuted.

## Cost

A step used to build its whole output before checking its size. Traces of the
instances that decline either way showed where the time went:

- On `kissing/kissing_3_3`, the first step with a size decline built about
  180 s of output before declining. The ranked order makes two such attempts,
  and the reified retry repeats the first.
- On `zankl/matrix-2-all-12`, a single linear candidate built for 480 s before
  its `termBudget` decline.

A step now declines once the terms of the atoms substituted so far, or the
nodes of the completed disjuncts, exceed the budget (`Kernel.disjuncts`). The
same attempts now decline in 0.7 s and 2–15 s respectively. The ranking's
size estimate no longer computes test points, whose discriminants took up to
30 s per candidate on a 24 000-node matrix; it uses `Kernel.pointBound`
instead.

A second e2e run of this branch before that change (`ranked`, the `reorder`
row above) ran alongside the run with it (`final`). Both decide the same instances as
`reorder`, with no losses. Wall time per instance:

| | `gauss` | `ranked` | `final` |
|---|---|---|---|
| instances timed out (900 s) | 10 | 13 | 0 |
| total over all 343 instances | 13 128 s | 15 952 s | 3 678 s |
| `kissing/kissing_3_3` | 293 s | 901 s | 11 s |
| `kissing/kissing_2_4` | 901 s | 901 s | 9 s |
| `zankl/matrix-2-all-12` | 20 s | 902 s | 89 s |
| `zankl/matrix-2-all-10` | 27 s | 87 s | 55 s |

Over the 283 instances neither `gauss` nor `final` timed out on, the median
paired change is −2.2 s, and the total falls from 4121 s to 3484 s.

The largest remaining slowdowns against `gauss` are the zankl matrix
declines. `matrix-2-all-5`, `-8` and `-12` each take about 70 s longer, where
the ranked order makes a dozen size-declined attempts in their 17-binder
universal block. The `hycomp/etcs_braking_2.01` instances also take up to 82 s
longer, but those are the instances that are now proved.

An attempt stops near the budget rather than exactly at it: by up to one atom
for terms, and up to one disjunct for nodes. The counts precede constant
folding. A sibling that folds to `false`, or a later disjunct that folds to
`true`, would have discarded what was counted, and the step declines all the
same. Folding at that scale did not change any instance's outcome.

Paired kernel replay on the goals of the Gauss timings
(`scripts/bench/virtual_subst_gauss.py`, 6 samples, `AB`/`BA`, one leased
CPU), as median paired change per file of three copies:

| goal | `ranked` − `gauss`: tactic | kernel | `final` − `ranked`: tactic | kernel |
|---|---|---|---|---|
| `Identity` | −0.090 s | +0.003 s | +0.090 s | +0.026 s |
| `Chain` (a three-binder `∀` block) | +0.025 s | −0.018 s | −0.065 s | −0.011 s |
| `AmGm` | −0.025 s | −0.003 s | −0.025 s | +0.006 s |

`final` counts sizes during the build, and the kernel reduces those counts
as well. All 72 runs succeeded, at load averages of
74–109. The raw records are in
`~/.local/state/hex/proof-probes/vs-reorder-20261214.jsonl` and
`vs-early-20261214.jsonl` on the measurement host. The coverage table is
reproduced by one `virtual_subst_coverage.py e2e --tree` run per checkout
followed by `compare main=… gauss=… reorder=…`.
