# F4 candidates: delayed reduction by default, dispatched on row length

This report measures one policy change. `Limits.delayedReduction` now defaults
to `true`, and untraced candidate matrices over primes 3 ≤ p < 2³¹ use the
exact delayed-reduction kernel when `Elimination.prefersDelayed` holds. That
requires known reducer rows of mean length at least 20 and at least six
reducer entries per column. Other matrices keep immediate reduction, and
`--delayed-reduction false` disables the kernel entirely. Traced and
certificate-producing matrices keep immediate reduction, as before.
Certificate generation, independent certification and kernel checking are not
measured.

## Exactness

The delayed kernel uses exact `UInt64` accumulators and produces the same rows
as immediate reduction. The dispatch is decided in Lean from the matrix shape
before the native call, so the native frame and its Lean model see the same
policy. On every process below, both arms have identical complete reduced bases
and identical statistics, including `work` and `allocatedBytes`. The F4 and
matrix emitter outputs equal the committed fixtures, all HexGroebner
conformance modules build, and the sampled, initialization and driver checks
pass. The driver check asserts the new default.

The certificate producer builds its matrices with provenance and the default
matrix limits, so it is not affected. Sampled F4 uses this route for its
deterministic stages. Those rows and counters are unchanged, and certification
reruns the traced producer rather than importing candidate counters. Delayed
reduction inside traced and certificate matrices is not implemented.

## Per-matrix crossover

Enabling the kernel for every eligible matrix made Noon slower by 2–7%
(first campaign below). To locate the crossover, a local instrumented build
timed every untraced candidate matrix of the fifteen inputs both ways
(delayed, immediate, immediate, delayed). The immediate arm is the ordinary
route: a native frame when the matrix fits one, otherwise the bounded native
continuation.

Delayed accumulation saves one modular reduction per pivot product, but it
normalizes every column of each target's span and cannot skip runs of zero
columns as the immediate scan does. It therefore pays when pivot rows are long
and the reducer block is dense relative to its width. Every Noon pair-batch
matrix has short reducer rows (mean length 6–17). Individual Noon matrices
range from 0.74 to 2.04 times the immediate time, and per input the delayed
kernel's total matrix time is 1.19–1.57 times as long. The final Noon-7
interreduction has long rows but only 4.3 reducer entries per column, and it
is 1.7 times slower. In the other families the delayed total matrix time is
0.64–0.79 of immediate per input; individual matrices with mean row length at
least 20 range from 0.50 to 1.08, the upper end being sub-millisecond frames.

The rule's two thresholds lie inside flat regions of that data. Row-length
thresholds from 18 to 20 give the same selection, and 24 or more forgo Katsura
gains. Entry-per-column thresholds from 5 to 8 give the same selection.
Over all matrices, the rule's matrix time relative to immediate reduction is
1.000 for Noon and within 0.02 of always-delayed for every other family. The
logs, the instrumentation patch and the threshold search are in the capsule.

## Matched measurements

A is main's policy: the `755527a05` driver run with
`--delayed-reduction false`, so its matrices take exactly the immediate route of
main `2c9954dcc`. B is the dispatch `7978bd1dd` with default options. Both are
built with Lean 4.35.0-rc3 and the host `cc` (GCC 11.5.0, with `-D_GNU_SOURCE`
added so the unrelated HexLLL provider compiles on this host). Binary SHA-256
values are in the capsule metadata.

Inputs come from the frozen [fixed corpus](hexgroebner-corpus.md)
`f4-fixed-corpus-v2` and match its manifest digests. Each input runs six
adjacent pairs, alternating AB and BA, on one automatically leased CPU (CPU 63)
of the shared AMD EPYC 9R14 host. Every run uses default degree scheduling,
grevlex, complete reduced output and the corpus protocol's large explicit
allowances. All 180 completed samples are retained; none was repeated or
discarded. The 1-minute load average before each process ranged from 19.0 to
47.0 (median 25.8). There is no quiet-host claim. Candidate time is the
driver's `candidateNanos`. Process time covers the whole child, including
startup, parsing and output.

| Input | Pairs | Median A candidate ms | Candidate B/A | Pair range | Process B/A | Peak RSS A/B KiB | Median 1-min load |
|---|---:|---:|---:|---|---:|---:|---:|
| cyclic7-31 | 6 | 288.9 | 0.8713 | 0.8589–0.8869 | 0.8779 | 23120/21648 | 27.4 |
| cyclic7-15 | 6 | 281.4 | 0.8859 | 0.8714–0.8957 | 0.8924 | 21576/21620 | 27.4 |
| kat8-31 | 6 | 26.9 | 0.8894 | 0.8830–0.8938 | 0.9183 | 10808/10864 | 26.9 |
| kat8-15 | 6 | 26.6 | 0.8823 | 0.8697–0.8928 | 0.9036 | 10804/10872 | 26.9 |
| eco11-31 | 6 | 1199.4 | 0.7858 | 0.7809–0.7939 | 0.7938 | 49084/53904 | 26.9 |
| eco11-15 | 6 | 1166.8 | 0.8050 | 0.7988–0.8102 | 0.8111 | 47668/52368 | 26.3 |
| noon6-31 | 6 | 62.3 | 1.0004 | 0.9913–1.0047 | 1.0008 | 12344/12400 | 25.8 |
| noon6-15 | 6 | 62.1 | 0.9994 | 0.9968–1.0022 | 1.0006 | 12344/12408 | 25.8 |
| noon7-31 | 6 | 347.3 | 1.0008 | 0.9935–1.0063 | 0.9998 | 32332/32368 | 25.4 |
| noon7-15 | 6 | 348.7 | 1.0005 | 0.9915–1.0080 | 1.0007 | 35384/35472 | 25.1 |
| reimer6-31 | 6 | 86.7 | 0.8994 | 0.8921–0.9068 | 0.9141 | 15416/15480 | 25.4 |
| reimer6-15 | 6 | 85.2 | 0.9166 | 0.9099–0.9219 | 0.9275 | 15416/15480 | 25.4 |
| KLYZ12-31 | 6 | 135449.9 | 0.7172 | 0.7071–0.7213 | 0.7174 | 605108/581332 | 25.3 |
| dense-quadratic8-31 | 6 | 96.7 | 0.7868 | 0.7811–0.7992 | 0.8140 | 16952/17008 | 19.1 |
| minrank_d_2_p_2_q_4_r_2-31 | 6 | 1.0 | 0.9858 | 0.9492–1.0287 | 0.9793 | 7760/7800 | 18.9 |

| Family | Dispatch B/A | Always delayed B/A (first campaign) |
|---|---:|---:|
| cyclic | 0.8786 | 0.8799 |
| kat | 0.8858 | 0.8850 |
| eco | 0.7954 | 0.7981 |
| noon | 1.0003 | 1.0454 |
| reimer | 0.9079 | 0.9117 |
| KLYZ | 0.7172 | 0.7106 |
| dense-quadratic | 0.7868 | 0.7870 |
| minrank | 0.9858 | 0.9502 |
| equal-family mean | 0.8648 | 0.8655 |

No family regresses. Noon's pair ranges straddle 1, and its family ratio
is 1.0003. The other families keep the always-delayed gains to within run-to-run
variation. The minrank input takes about 1 ms, so its ratio is mostly noise.
Peak RSS changes only by allocator-placement noise, apart from the Eco-11
increase of about 10% from the wider accumulator.

The first campaign, with A main `2c9954dcc` and B `755527a05` (always delayed
where eligible), used the same protocol on CPU 73 (load 22.1–161.2, median
29.6). Its full table is in the earlier capsule. An intermediate campaign of
the row-length condition alone was stopped after 147 samples, during
KLYZ-12, when the crossover data showed the final Noon-7 matrix
needed the entry-per-column condition. Its samples are retained, and it
recorded Noon at 1.0034.

These are development-suite observations on one shared host, not the SPEC's
held-out acceptance suite. No msolve comparison was run, because the host has
no msolve installation.

## Raw records

- [raw/delayed-default-755527a05.tar.gz](raw/delayed-default-755527a05.tar.gz):
  the first campaign.
- [raw/delayed-dispatch-7978bd1dd.tar.gz](raw/delayed-dispatch-7978bd1dd.tar.gz):
  the dispatch campaign (`campaign/`), the stopped row-length-only fragment
  (`len-only-partial/`) and the per-matrix crossover logs, instrumentation
  patch and threshold search (`crossover/`).

Each campaign has `samples.jsonl` with every process (arm, order, load,
candidate and wall time, peak RSS, basis digest and statistics), campaign
metadata with binary and input digests, and the spawn helper source. Recompute
a table with `scripts/bench/groebner_ab.py` (added by #11068):

```bash
python3 scripts/bench/groebner_ab.py summary <extracted>/campaign
```

This change is part of [#10987](https://github.com/kim-em/hex-dev/issues/10987);
no performance milestone is claimed.
