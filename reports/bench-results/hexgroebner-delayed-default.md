# F4 candidates: delayed reduction by default

This report measures one policy change: `Limits.delayedReduction` now defaults
to `true`. Untraced candidate matrices over primes 3 ≤ p < 2³¹ therefore use
the exact delayed-reduction kernel unless the caller passes
`--delayed-reduction false`. Traced and certificate-producing matrices keep
immediate reduction, as before. Certificate generation, independent
certification and kernel checking are not measured.

## Exactness

The delayed kernel uses exact `UInt64` accumulators and produces the same rows
as immediate reduction. On every one of the 180 processes below, the two arms
have identical complete reduced bases and identical counters, including
`work`. The F4 and matrix emitter outputs equal the committed fixtures, all
HexGroebner conformance modules build, and the sampled, initialization and
driver checks pass. The driver check now asserts the new default.

The certificate producer builds its matrices with provenance and the default
matrix limits, so it is not affected. Delayed reduction inside traced and
certificate matrices is not implemented.

## Matched measurement

A is `origin/main` `2c9954dcc`; B is `755527a05`, which is that commit with
only the default changed. Both are built with Lean 4.35.0-rc3 and the host
`cc` (GCC 11.5.0, with `-D_GNU_SOURCE` added so the unrelated HexLLL provider
compiles on this host). Binary SHA-256 values are in the capsule metadata.

Inputs come from the frozen [fixed corpus](hexgroebner-corpus.md)
`f4-fixed-corpus-v2` and match its manifest digests. Each input runs six
adjacent pairs, alternating AB and BA, on one automatically leased CPU
(CPU 73) of the shared AMD EPYC 9R14 host. Every run uses default degree
scheduling, grevlex, complete reduced output and the corpus protocol's large
explicit allowances. Neither arm gets an extra option.

All 180 completed samples are retained; none was repeated or discarded. The
1-minute load average before each process ranged from 22.1 to 161.2 (median
29.6). The high values came from other host activity during the last three
inputs. There is no quiet-host claim. Candidate time is the driver's
`candidateNanos`. Process time covers the whole child, including startup,
parsing and output.

| Input | Pairs | Median A candidate ms | Candidate B/A | Pair range | Process B/A | Peak RSS A/B KiB | Median 1-min load |
|---|---:|---:|---:|---|---:|---:|---:|
| cyclic7-31 | 6 | 286.5 | 0.8766 | 0.8643–0.8905 | 0.8831 | 23096/21560 | 30.6 |
| cyclic7-15 | 6 | 281.2 | 0.8831 | 0.8742–0.9031 | 0.8866 | 21560/21576 | 30.5 |
| kat8-31 | 6 | 26.9 | 0.8901 | 0.8721–0.9162 | 0.9119 | 10832/10824 | 30.4 |
| kat8-15 | 6 | 26.8 | 0.8799 | 0.8697–0.8922 | 0.8832 | 10808/10808 | 30.4 |
| eco11-31 | 6 | 1202.2 | 0.7839 | 0.7806–0.7890 | 0.7923 | 49068/53876 | 29.7 |
| eco11-15 | 6 | 1158.5 | 0.8125 | 0.8074–0.8172 | 0.8184 | 47660/52304 | 28.2 |
| noon6-31 | 6 | 62.6 | 1.0219 | 1.0110–1.0328 | 1.0163 | 12384/13880 | 26.7 |
| noon6-15 | 6 | 62.8 | 1.0244 | 1.0129–1.0379 | 1.0161 | 12344/13880 | 26.7 |
| noon7-31 | 6 | 348.8 | 1.0690 | 1.0574–1.0800 | 1.0636 | 32312/32312 | 26.3 |
| noon7-15 | 6 | 349.8 | 1.0674 | 1.0573–1.0738 | 1.0595 | 35384/32344 | 26.5 |
| reimer6-31 | 6 | 87.0 | 0.9018 | 0.8937–0.9098 | 0.9132 | 15408/15440 | 26.3 |
| reimer6-15 | 6 | 85.6 | 0.9217 | 0.9165–0.9332 | 0.9264 | 15440/15408 | 26.3 |
| KLYZ12-31 | 6 | 142360.6 | 0.7106 | 0.6987–0.7373 | 0.7108 | 605324/580680 | 48.0 |
| dense-quadratic8-31 | 6 | 96.9 | 0.7870 | 0.7831–0.7969 | 0.8084 | 16976/16944 | 75.0 |
| minrank_d_2_p_2_q_4_r_2-31 | 6 | 1.1 | 0.9502 | 0.8840–1.0518 | 0.9570 | 7736/7728 | 75.0 |

| Family | Candidate B/A |
|---|---:|
| cyclic | 0.8799 |
| kat | 0.8850 |
| eco | 0.7981 |
| noon | 1.0454 |
| reimer | 0.9117 |
| KLYZ | 0.7106 |
| dense-quadratic | 0.7870 |
| minrank | 0.9502 |
| equal-family mean | 0.8655 |

Delayed reduction is faster on seven of the eight families. The gain is
largest where elimination dominates: KLYZ-12, Eco-11 and dense quadratic
systems. Noon is slower by 2–7% in every pair. Its matrices are small and very
sparse, and its time is dominated by symbolic preprocessing and pair
installation, so the kernel's setup cost is not recovered. A size- or
density-based dispatch could keep immediate reduction for such matrices; it is
not part of this change. The minrank input takes about 1 ms, so its ratio is
mostly noise. Peak RSS changes only by allocator-placement noise, apart from
the Eco-11 increase of about 10%.

These are development-suite observations on one shared host, not the SPEC's
held-out acceptance suite. No msolve comparison was run, because the host has
no msolve installation.

## Raw records

The capsule
[raw/delayed-default-755527a05.tar.gz](raw/delayed-default-755527a05.tar.gz)
retains:

- `samples.jsonl`, with every process: arm, order, load, candidate and wall
  time, peak RSS, basis digest and counters;
- campaign metadata, with binary and input digests;
- the spawn helper source.

Recompute the tables with

```bash
python3 scripts/bench/groebner_ab.py summary <extracted>/campaign
```

This change is part of [#10987](https://github.com/kim-em/hex-dev/issues/10987);
no performance milestone is claimed.
