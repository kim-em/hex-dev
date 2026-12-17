# MetiTarski second-stage degree ladder

The input is `Yⁿ + α³ + 1` for `n = 3,5,7,9`. Here α is the least real
root of the exact degree-15 polynomial from de Moura and Passmore,
CADE 2013, section 4. Degree three is the original second-stage problem;
the higher odd degrees form a derived scaling family. The original
transcription and the unsupported printed `tower8` premise are recorded in
[the input report](../../real-closure-phase4.md).

The computational operation is the native complete-root producer in
`Hex.RealClosure.Bench.measureMetiSecond`. The same coefficient field and
selected embedding are used at each degree. Construction of the degree-15
predecessor, least-root checks and second polynomial takes place in the
measured runner's setup, outside its inner timer. The timer includes complete
second-stage root production, the root-count check, an input-function
reference read, full coefficient-prefix extraction and normalization, and
the ordinary harness hash/consumer. Functional root equations,
coefficient/evidence serialization and independent oracle checks are outside
timing. Preparation is forced before timing, followed by one explicit untimed
second-stage warm-up in every child. This makes the reported operation follow
a previous call at every degree; ordinary harness autotuning may make further
probe calls. The child timeout includes preparation and this warm-up. A runtime function read inside
every iteration takes the full coefficient count; this argument controls
actual input data and keeps the pure root producer inside the timed loop.
The prefix is proved to be literally the original polynomial at its full size.

## Protocol

The source is committed and clean before capture. The driver checks the
lean-bench pin, builds and snapshots both executables, binds their hashes and
records dependency pins, compiler, host, CPU model and initial activity.
It leases one automatically selected CPU and pins the parent and all children
to it. Activity is context; every completed point is retained.

Before timing, the snapshot emits each original polynomial, predecessor
selection and second-stage descriptor. Both native replays, the root equation
and multiplicity are checked. The FLINT oracle independently reconstructs
the selected predecessor and exact coefficients, constructs the unique
negative odd radical, and checks the descriptor interval and Thom word.
For positive `c = α³ + 1`, odd `Yⁿ+c` has exactly one real root, and
`n*β^(n−1)` is nonzero. This avoids repeating expensive global canonical
power arithmetic for an already constructed exact radical. The oracle checks
semantic root selection; it does not reimplement the native replay checker.
Functional snapshot emission must match the committed fixtures byte for byte.
The benchmark snapshot also emits the exact polynomial from its measured input
constructor; its degree, actual predecessor descriptor, first polynomial and coefficient serialization must
match that independently checked fixture.

The ordinary lean-bench custom schedule runs six fixed trial-major rounds,
visiting degrees `3,5,7,9` in each. Its 0.5-second target guides ordinary
autotuning toward a final batch just past half that duration; a slower call
is reported alone. Actual batch durations and repeat counts are retained.
The operational child timeout is 120 seconds. There is one
capture and no automatic rerun or dropped attempt. Caps and errors remain
in the export and report, including when the harness returns exit status 2
with a complete failed-point export; incomplete rungs cannot establish the full-family
model. Raw total nanoseconds and
inner-repeat counts are retained in the harness export. The capture process
has a 3600-second operational safeguard. A process timeout retains command
logs and failure metadata, but lean-bench only writes its export at the end,
so an interrupted parent may not retain individual point records.

The declared model is `n³` for this fixed coefficient context. The report
includes every per-degree median and range, `time/n³`, compact polynomial
bytes and complete selected-descriptor bytes. The ordinary harness's verdict,
slope and dropped-leading count are retained separately. These finite
shared-host observations do not prove asymptotic or total bit complexity.
They do not establish whole-library Phase 4 readiness or cover other tower
families, normalization policies or the unsupported `tower8` input.

## Commands

```sh
python3 scripts/bench/real_closure_metitarski_scaling.py \
  --output /absolute/external/capture-directory \
  --oracle-python /absolute/path/to/pinned-python
python3 scripts/bench/analyze_real_closure_metitarski_scaling.py \
  /absolute/external/capture-directory
```

The pinned oracle is python-flint 0.9.0 / FLINT 3.6.0. Existing CI builds the
functional emitter, compares its four rows with the committed fixtures and
runs the independent semantic and mutation checks. Scientific timing is
collected separately on the shared host.

<!-- metitarski-results -->
## Retained results

Measured source: `14b03f863df9341f411a1f3df7461f41b82d4ab7`.

Completed samples: 24 of 24 attempts.

| Degree | Completed trials | Median ms | Range ms | Median ms / n³ | Head bytes | Descriptor bytes |
| --- | --- | --- | --- | --- | --- | --- |
| 3 | 6 | 213.826 | 147.106–259.516 | 7.919 | 59 | 21688 |
| 5 | 6 | 469.475 | 314.137–533.768 | 3.756 | 65 | 60790 |
| 7 | 6 | 731.902 | 611.720–984.343 | 2.134 | 71 | 121854 |
| 9 | 6 | 1299.439 | 1051.705–1600.144 | 1.782 | 77 | 204318 |

Harness verdict: `inconclusive`; slope: `-1.404948`; leading points dropped: `0`.

The ranges and medians use every completed trial. The raw export retains each
batch duration, repeat count, signal-floor flag and failure status; the derived
analysis retains them by degree. The harness verdict is reported separately
from these descriptive observations. This finite ladder does not establish
asymptotic complexity or acceptance of the other Phase 4 families.
<!-- /metitarski-results -->

[Raw capture and source snapshots](../real-closure-metitarski-scaling-14b03f/README.md).

## Interpretation and host context

The measured normalized median falls from 7.919 to 1.782 ms/n³ over degrees
3 through 9. On this finite ladder, observed time grows more slowly than n³.
A threefold degree range and substantial cost at degree 3 cannot distinguish
a constant term from the asymptotic order. This neither confirms n³ as a tight
model nor refutes it as an upper bound; the harness verdict remains inconclusive.

The retained manifest records the 96-CPU AMD EPYC host, the automatically
selected CPU and the parent's pinned affinity. Its one-minute load average is
143.375 before timing and 53.635 afterward. At degree 9, trials 0–2 take
1.534–1.600 s and trials 3–5 take
1.052–1.065 s. Activity and timings changed during the same capture; this is
recorded context, not a causal attribution or a reason to remove observations.
Every fixed trial visits all four degrees, and the raw points retain these
within-trial comparisons. No unchanged rerun was collected.

The signal-floor multiplier is explicitly 1, against a measured child-spawn
floor of 156.199 ms. Every point's signal-floor flag remains available. The
ordinary multiplier of 10 would flag most calls in this ladder. This setting
and the wide ranges limit how much can be inferred from the finite measurements.

The separate functional commands include degree-15 predecessor construction,
second-stage root production, native query construction, both replays and
serialization. They took 9.655, 13.773, 31.019 and 84.430 s for
degrees 3, 5, 7 and 9 in this capture. These are whole-command observations;
they do not isolate the cost of replay or any other component. CI checks all
four declared inputs, so this functional path adds work to its existing single
oracle job. The root-producer timer excludes those operations. Their growth
and the other stage-specific counters and profiles remain separate Phase 4
obligations.

`measureMetiSecond` is the authoritative registration for this captured
protocol. The existing `runMetiSecond` registration remains available for
legacy pure-runner comparisons and profiling; its preparation and timed region
have a different boundary. Both are exercised by ordinary `bench verify`.
These scientific tables contain only `measureMetiSecond`. The executable
snapshots remain in the external retained capture named in the manifest;
the committed archive contains their hashes and source snapshots, not copies
of those executables.

The measured source is the pre-rebase commit
`14b03f863df9341f411a1f3df7461f41b82d4ab7`, retained by the published upstream tag
`issue-10378-metitarski-scaling-source-14b03f`. That tag preserves the full
library, build configuration and dependencies used in the capture. The PR
was subsequently rebased onto upstream main, which adds unrelated library
changes; its measured bench, emitter, capture, analyzer and oracle sources
match all seven frozen snapshots. The post-capture archive verifier and
reports are additional files. Rebuilding the measured operation means
checking out the published tag, rather than inferring its library source
from the current branch or just the seven snapshots.

## Current-code capture and disposition

A second capture used the same registered schedule and settings on a newer
build: source `10893cb49ffc451e7a24bfafdcd8eb82202132dd` (Lean 4.37.0-rc2 and a
newer lean-bench pin), on one leased CPU. The one-minute load average was 148.14 when the
timing command started. All 24 of 24 samples completed.
[Archive and analysis](../real-closure-metitarski-scaling-10893c/README.md);
its tables are generated by `scripts/bench/archive_real_closure_metitarski_scaling.py`
from the retained raw points. Home-directory interpreter paths in the copied
records were replaced by `~/` before archiving.

| Degree | Median ms | Range ms | Median ms / n³ |
| --- | --- | --- | --- |
| 3 | 138.248 | 137.441–139.623 | 5.120 |
| 5 | 273.828 | 271.173–289.029 | 2.191 |
| 7 | 501.106 | 494.845–504.609 | 1.461 |
| 9 | 830.343 | 823.108–844.323 | 1.139 |

Harness verdict: `inconclusive`; slope `-1.377891`. The ranges are narrow, and
time divided by `n³` falls monotonically, as in the first capture. Between
degrees 3 and 9 the median grows by a factor of 6.0, a local exponent of about
1.6. Functional commands took 0.6, 3.8, 17.8 and 63.3 s. The capture again uses
signal-floor multiplier 1 against a 33.942 ms spawn floor; ten of the 24
batches (four at degree 3, all six at degree 5) fall below the ordinary 10×
floor. The library SPEC does not fix this derived 3/5/7/9 ladder, so the
multiplier-1 exception does not meet the conditions of SPEC/benchmarking.md
for scientific use: these timings are reported observations, not scientific
validation.

**Status: open.** The `n³` declaration was never independently derived (see
the adjacent comment in `bench/HexRealClosure/Bench.lean` and the
[counter diagnostic](../real-closure-metitarski-counts/README.md)), so the
inconclusive verdict is neither evidence of a defect nor a passing model check,
and it does not call for a further unchanged rerun. Both captures show growth
slower than `n³` on degrees 3–9. The counter diagnostic, on an older build
with a different boundary, found flat selected outer counters (gcd, Yun,
signed-chain, BKR) and growing selected sign-dispatch and integer-gcd counters;
it does not count all coefficient operations or operand bit sizes. Closing this
item needs one of the routes of SPEC/benchmarking.md §Choosing the complexity
claim: an independently derived model validated on measurements collected
after it is derived, or a cited upper bound covering the timed work, each with
a passing check on a qualifying scientific run (which
needs a registration that meets the signal-floor conditions); or
representative observations with a complete retained schedule and explicit
bounds and limitations, which need a source explanation of which costs vary
and why (operand inventories or attribution), an operation bound, and time and
memory at sizes spanning the intended downstream range. None of these is
supplied here.

## Capture after literal-unit normalization

`Sturm.normalize` now sends a nonzero constant chain entry to the literal
`1` or `-1` instead of the product of the inverse factor with that constant.
For this family the product was an unreduced representative of one, which
the terminal pseudo-division raised to the `n`-th power. A third capture
used the same driver, registered schedule and settings on the measured
source `04641923f47d72ba3bf5ce1c18ffa15e52726f97` (Lean 4.37.0-rc2, the
same lean-bench pin as the second capture), on one leased CPU. The
one-minute load average was 75.05 when the timing command started. All 24
of 24 samples completed.
[Archive and analysis](../real-closure-metitarski-scaling-046419/README.md);
the tables are generated by `scripts/bench/archive_real_closure_metitarski_scaling.py`
from the retained raw points. Home-directory interpreter paths in the copied
records were replaced by `~/` before archiving.

| Degree | Median ms | Range ms | Median ms / n³ | Descriptor bytes |
| --- | --- | --- | --- | --- |
| 3 | 63.778 | 63.172–64.542 | 2.362 | 980 |
| 5 | 64.428 | 64.049–64.623 | 0.515 | 1034 |
| 7 | 64.494 | 63.841–64.952 | 0.188 | 1088 |
| 9 | 65.254 | 65.216–65.791 | 0.090 | 1142 |

Harness verdict: `inconclusive`; slope `-2.981325`. Between degrees 3 and 9
the median grows by a factor of 1.02, and the selected descriptor shrinks
from 21688–204318 bytes to 980–1142 bytes. Functional commands took 0.3, 0.5,
1.1 and 1.8 s. The capture again uses signal-floor multiplier 1, against a
35.025 ms spawn floor; all 24 batches fall below the ordinary 10× floor, so
these timings are reported observations, not scientific validation, for the
reasons given above. The `n³` declaration remains underived and the status
above remains open: on this ladder the timed operation no longer grows
measurably with `n`, which a model for this family must account for.
