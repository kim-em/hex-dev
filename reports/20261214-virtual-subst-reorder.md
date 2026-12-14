# Ranked elimination within a quantifier block

`Kernel.qe` eliminates each block of like quantifiers in ranked order: a
coordinate with a Gauss pivot first, then the least degree, then the innermost
source binder. It attempts only candidates whose predicted output fits the
budget. The tactic retries in the reified order when the ranked order does not
finish ([SPEC](../SPEC/Libraries/hex-virtual-subst.md#composition-and-tactic-surface)).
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

Wall time per instance, over the 280 instances neither run timed out on:

- the median paired change is −1.8 s;
- the total is 4511 s, against 4062 s for `gauss`.

Most of the extra time is in instances that decline either way:

- `zankl/matrix-2-all-12`, `-8` and `-5` declined in about 20 s with `gauss`
  and now time out. The ranked order keeps eliminating linear coordinates of
  their 16-binder universal blocks while the matrix grows, then still stalls.
- `kissing/kissing_3_3` takes 697 s against 293 s.
- In the other direction, `kissing/kissing_2_4` and `random2-3` no longer time
  out.

A first version attempted every candidate of a step under the full budget.
The zankl matrix instances then ran to the timeout: each failed attempt built
an output of up to `maxNodes` before declining, which took 100–200 s per
candidate. The feasibility filter skips those attempts.

Paired kernel replay on the goals of the Gauss timings
(`scripts/bench/virtual_subst_gauss.py --base` on the `gauss` checkout, 6 samples,
`AB`/`BA`, one leased CPU, load average 74–99), as median paired change per
file of three copies:

| goal | tactic | kernel |
|---|---|---|
| `Identity` | −0.090 s | +0.003 s |
| `Chain` (a three-binder `∀` block) | +0.025 s | −0.018 s |
| `AmGm` | −0.025 s | −0.003 s |

All 36 runs succeeded. The raw records are in
`~/.local/state/hex/proof-probes/vs-reorder-20261214.jsonl` on the measurement
host. The coverage table is reproduced by one `virtual_subst_coverage.py e2e
--tree` run per checkout followed by `compare main=… gauss=… reorder=…`.
