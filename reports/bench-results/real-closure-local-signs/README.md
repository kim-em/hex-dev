# Local signs versus infinitesimal sector samples

The [protocol](protocol.md) fixes the inputs, the two arms and the adjacent
alternating schedule. The inputs are the boundaries and polynomials of the
[matched sector sample comparison](../real-closure-samples/README.md). All 48
arms completed across six trial-major rounds. Before timing, fresh native output
for all sixteen functional arms matched the committed fixture and the pinned
Z3 RCF / python-flint oracle. The oracle checks the localSigns vector at
`sqrt(2) + ε` in an independent infinitesimal context.

Measured source: `b75c1797dc681df00da4af2720b1b99d1f971517`, on this project's
shared cloud-desktop host. One CPU (73 of 192) was selected by
`scripts/bench/cpu_lease.py`. The 1-minute load average during the capture
ranged from 6.35 to 11.8, with median 6.77; it is recorded as context only.
After capture, the host name was replaced by `cloud-desktop` in every artifact
and the artifact digests were recomputed. The executable is omitted from
[capture.tar.gz](capture.tar.gz); [archive-index.json](archive-index.json)
retains its digest.

## Batch per-call estimates

Each cell summarizes six completed batch estimates. Ratios are formed from
adjacent arms in the same round. These are shared-host observations; no
significance test or asymptotic bound is inferred.

| Gap exponent k | localSigns median ms (range) | Infinitesimal median ms (range) | Median paired localSigns / infinitesimal (range) |
| --- | --- | --- | --- |
| 0 | 0.031113 (0.030951–0.031210) | 0.518507 (0.491024–0.522763) | 0.0600 (0.0594–0.0636) |
| 4 | 0.031233 (0.028362–0.031455) | 0.520741 (0.483361–0.564519) | 0.0592 (0.0548–0.0645) |
| 8 | 0.029787 (0.028338–0.031275) | 0.493787 (0.483031–0.517510) | 0.0590 (0.0552–0.0646) |
| 12 | 0.028716 (0.028420–0.032981) | 0.486472 (0.480424–0.565550) | 0.0585 (0.0554–0.0686) |

In every retained pair, localSigns took about 6% of the infinitesimal arm's
time, roughly a 17× difference. The infinitesimal arm rebuilds the boundary's
algebraic context over a new infinitesimal base and evaluates there. localSigns
evaluates the polynomial and, where it vanishes, its derivative at the
existing selected root, with no enlargement. Neither timed path constructs
the upper boundary. Over the four tested inputs, the timings vary little with
`k`, although both arms evaluate `X² - (2 + 2^(-k))`, whose coefficient changes
with `k`. The infinitesimal medians
are higher than in the earlier capture (about 0.30 ms on another host). Those
absolute values are host-specific and are not compared across captures.

The localSigns arm fills the sample-shaped result with the lower boundary
root. Its timed check therefore forces that boundary's sign together with the
exact sign vector. As in the other arms, the exported hash `1` is a success
marker. The functional fixture records the sign vector, and the oracle checks it.

localSigns returns only signs, with no sample value. That suffices for
consumers that need the sector's sign vector, such as `rcf` with fixed real
coefficients. A consumer that needs a sample point inside an extension still
needs the infinitesimal or midpoint construction.

The family has a rational base, one selected quadratic lower boundary and two
quadratic polynomials, one of which vanishes at the boundary. Other sector
kinds, higher multiplicities, deeper towers and ordinary-real reconstruction
are outside this capture. Other Phase 4 obligations remain in the
[coverage table](../../real-closure-phase4.md#measurement-coverage-and-remaining-work).

## Recompute

Extract `capture.tar.gz` into a fresh directory and run:

```sh
python3 scripts/bench/analyze_real_closure_samples.py /path/to/extracted \
  --archive-index reports/bench-results/real-closure-local-signs/archive-index.json \
  --output /tmp/local-signs-analysis.json
```

The analyzer reads the registered pairs from the capture metadata. It verifies
every retained artifact digest, all 48 scheduled positions, the source and
function bindings, the consumer hashes, complete batches and paired rounds.
[analysis.json](analysis.json) retains every estimate and raw batch.
