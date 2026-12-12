# F4 orchestration: profile of medium systems and unboxed loop state

This report profiles candidate production on medium development systems and
measures one change: the hottest Lean-side F4 loops keep their state in
explicit arguments instead of per-iteration tuples. Outputs, work charges,
exhaustion prefixes and every logical counter are unchanged. Certificate
generation, independent certification and kernel checking are not measured.

## Profile of the medium systems on main

Main `2c9954dcc` (`hexgroebner_compute`, default degree scheduling, grevlex,
p = 2147483647, large explicit allowances). The host has no `perf`; an
`LD_PRELOAD` `ITIMER_PROF` sampler (4 ms kernel tick) recorded unwound stacks
over repeated processes: Cyclic-7 80 processes (2325 samples), Noon-7 50
(1826), Eco-11 20 (2462), Katsura-8 200 (523). Percentages are inclusive
shares of all process samples, including startup and output; phases overlap
where one calls another. They are diagnostic weights, not latency estimates.

| Phase | cyclic7 | noon7 | eco11 | kat8 |
|---|---:|---:|---:|---:|
| Matrix elimination (native scan dominates) | 37.6 | 14.5 | 64.0 | 42.1 |
| Pair installation (Gebauer–Möller) | 20.1 | 21.9 | 7.4 | 11.7 |
| — of which LCM interning in the global table | 6.3 | 10.9 | 3.3 | 6.3 |
| Symbolic preprocessing (incl. column sort) | 12.0 | 35.4 | 11.3 | 18.0 |
| Multiplied rows (`ReducerCache.multiply`) | 15.2 | 16.4 | 8.8 | 11.8 |
| Pair rows (`PairRows.prepare`) | 9.2 | 7.6 | 4.8 | 6.5 |
| Identifier merge sort (columns, LCMs) | 5.6 | 13.6 | 3.3 | 5.2 |
| Matrix translation (column map, row encode) | 4.6 | 4.7 | 2.8 | 2.9 |
| Pair selection and chain test | 4.2 | 3.2 | 1.8 | — |
| Reducer trie build | 3.4 | — | 1.4 | 1.3 |
| Final interreduction | 4.2 | 5.2 | 2.6 | 3.2 |
| Output formatting (driver) | — | 2.9 | 1.8 | 5.7 |
| Leaf in allocator / refcount runtime | 23.1 | 30.2 | 15.4 | 25.6 |

The runtime share is diffuse: no single caller owns more than about 2.6% of
all samples. The largest owners are the native monomial lookup, the merge-sort
loop, the pair-installation loop, the trie divisor enumeration and the
minimal-leading-monomial scan. Generated C showed the loop state of those Lean
`for` loops being rebuilt as tuples on every iteration.

## Change

Generated C for the loops above rebuilt their mutable state as nested pairs on
every step, with a fresh allocation on any branch the compiler could not reuse.
The candidate rewrites these as tail-recursive helpers with explicit arguments:

- the bottom-up identifier merge sort used for matrix columns and installation LCMs;
- the reducer-trie divisor enumeration used by the chain criterion, which now
  accumulates work locally and commits the exact charged prefix once;
- the minimal-leading-monomial scan of final interreduction;
- the reducer-trie edge search, whose new edge is now appended in place;
- the Gebauer–Möller test of each LCM against earlier minimal LCMs, charged
  through `Computation.spendEach`, which commits exactly the prefix of
  successive unit charges that fits.

The monomial-table call wrapper is also inlined, so LCM and quotient interning
no longer passes through a closure.

Work charges are identical. On the fifteen inputs below every one of the 180
processes has an identical complete reduced basis and identical counters,
including `work` and `allocatedBytes`. Eighty further runs with randomly chosen
work limits on Katsura-8 and Noon-5 produce byte-identical exhaustion results
(status, resource and all counters). The F4 and matrix emitter outputs equal the
committed fixtures, all HexGroebner conformance modules build, and the sampled
checks report 1134 native/scalar/direct/resumed agreements. The certificate
producer shares `PairQueue.install`, `ReducerIndex` and `Computation.minimal`,
so both producers change identically.

## Matched measurement

A is `origin/main` `2c9954dcc`; B is `15378da15`. Both are built with Lean
4.35.0-rc3 and the host `cc` (GCC 11.5.0, with `-D_GNU_SOURCE` added so the
unrelated HexLLL provider compiles on this host); binary SHA-256 values are in
the capsule metadata. Inputs come from the frozen
[fixed corpus](hexgroebner-corpus.md) `f4-fixed-corpus-v2` and match its
manifest digests. Each input runs six adjacent pairs alternating AB/BA on one
automatically leased CPU (CPU 9) of the shared AMD EPYC 9R14 host, with
default degree scheduling, grevlex, complete reduced output and the corpus
protocol's large explicit allowances. All 180 completed samples are retained;
none was repeated or discarded. The 1-minute load average before each process
ranged 28.2–36.4 (median 30.1); there is no quiet-host claim. Candidate time is
the driver's `candidateNanos`; process time is the whole child including
startup, parsing and output.

| Input | Pairs | Median A candidate ms | Candidate B/A | Pair range | Process B/A | Peak RSS A/B KiB | Median 1-min load |
|---|---:|---:|---:|---|---:|---:|---:|
| cyclic7-31 | 6 | 291.7 | 0.9356 | 0.9315–0.9475 | 0.9395 | 23088/23104 | 36.4 |
| cyclic7-15 | 6 | 286.6 | 0.9241 | 0.9132–0.9332 | 0.9280 | 21572/21552 | 35.0 |
| cyclic7-2 | 6 | 191.3 | 0.8922 | 0.8883–0.8946 | 0.8968 | 15412/15408 | 34.2 |
| kat8-31 | 6 | 27.3 | 0.9808 | 0.9343–1.1759 | 0.9852 | 10808/10820 | 34.2 |
| kat8-15 | 6 | 27.1 | 0.9398 | 0.9293–0.9488 | 0.9504 | 10808/10824 | 34.2 |
| kat8-2 | 6 | 0.5 | 0.9341 | 0.7543–1.2240 | 0.9616 | 7736/7728 | 34.2 |
| eco11-31 | 6 | 1242.5 | 0.9708 | 0.9590–0.9883 | 0.9721 | 49064/50700 | 31.8 |
| eco11-15 | 6 | 1195.8 | 0.9599 | 0.9150–0.9849 | 0.9616 | 47664/49156 | 28.9 |
| eco11-2 | 6 | 137.8 | 0.9015 | 0.8943–0.9211 | 0.9056 | 15416/15424 | 28.2 |
| noon6-31 | 6 | 63.5 | 0.9156 | 0.9087–0.9238 | 0.9257 | 12344/13896 | 28.2 |
| noon6-15 | 6 | 62.9 | 0.9126 | 0.9055–0.9210 | 0.9229 | 12356/12336 | 29.9 |
| noon7-31 | 6 | 369.5 | 0.9082 | 0.8517–0.9978 | 0.9136 | 32304/32304 | 29.9 |
| noon7-15 | 6 | 373.6 | 0.8977 | 0.8528–0.9627 | 0.9026 | 35384/33864 | 29.5 |
| reimer6-31 | 6 | 87.3 | 0.9458 | 0.9419–0.9518 | 0.9522 | 15440/15432 | 30.1 |
| reimer6-15 | 6 | 85.8 | 0.9388 | 0.9325–0.9470 | 0.9463 | 15416/15400 | 30.1 |

| Family | Candidate B/A |
|---|---:|
| cyclic | 0.9171 |
| kat | 0.9513 |
| eco | 0.9436 |
| noon | 0.9085 |
| reimer | 0.9423 |
| equal-family mean | 0.9324 |

The Katsura-8 p=2147483647 range includes one 1.1759 pair; Katsura-8 over F₂
takes 0.5 ms and its ratio is dominated by noise. Peak RSS is unchanged except
noise from allocator placement. These are development-suite observations on
one shared host, not the SPEC's held-out acceptance suite; no msolve comparison
was run because the host has no msolve installation.

## Remaining costs

The largest remaining costs outside the native elimination kernel are:

- Gebauer–Möller installation, about 600 ns per considered pair on Cyclic-7.
  Roughly 40% is interning every pair's LCM into the global monomial table
  (hash probes that miss cache), the rest per-pair Lean bookkeeping. An
  experiment that held installation LCMs in a Lean scratch table and interned
  only retained pairs' LCMs was slower (candidate B/A 1.00–1.14 against this
  change's baseline); a native bounded installation kernel, or a per-round LCM
  table as msolve uses, is the next step.
- Symbolic preprocessing and multiplied-row formation (12–35%), where the
  per-round symbolic table is separate work.
- Column sorting by monomial comparisons (3–14%); keyed comparisons on the
  cached degree are a smaller follow-up.
- Allocator and reference-count work, spread across many call sites; matrix
  buffers are still rebuilt each round.

## Raw records

Capsule [raw/orchestration-loops-15378da15.tar.gz](raw/orchestration-loops-15378da15.tar.gz)
(SHA-256 `cca36cb627ce253d521047f3a58096426a38e533765fdeb76ebeda9c55a3a3f8`)
retains `samples.jsonl` (every process: arm, order, load, candidate and wall
time, peak RSS, basis digest, counters), campaign metadata with binary and
input digests, the spawn helper, the sampler and symbolizer sources and the
symbolized main-branch profiles. Recompute the table with

```bash
python3 scripts/bench/groebner_ab.py summary <extracted>/campaign
```

This change is part of [#10987](https://github.com/kim-em/hex-dev/issues/10987);
no performance milestone is claimed.
