# Algebraic five-stage tower: `r₂` cost attribution

**Measured.** Where the eager arm spends its time during the `r₁` stage and
during the part of the `r₂` stage that runs before a process cap. The
[capture](../README.md) records that neither full-tower arm printed a stage
marker after `r₁` within its 1800 s cap. This report attributes the observed
cost to source operations. It does not predict the total cost of `r₂`.

**Instrumentation.** [instrumentation.patch](instrumentation.patch) is the
complete diff, against source `a3631743541c4e289ffb20101001c12322d4b755`,
that adds inclusive timers around `Context.signPoly`, `Context.queryPoly`,
`Context.intervalSign?`, `Context.singleSign?`, `Context.signQuery`,
`Context.reduce`, the polynomial product inside `Element.mul` before `ofPoly`
packing, `Element.inv`, Yun and the complete-root
phases. A timer label `name@k` means the call ran inside `k` enclosing
`signPoly` calls. Times are inclusive and nested timers overlap. The patch
also adds a probe as the compiled implementation of `Context.signQuery`. For
each call it runs the BKR producer's query preparation, tree construction
(`buildTreeFrom`) and replay check (`Replay.check`) separately. It then builds
one more certificate for every Tarski moment in the tree, timed and
classified by tree node, and finally calls the unmodified producer.

All runs use the eager arm on one leased CPU each. Counters count completed
calls. They are printed at each stage end (labels `r0`, `r1`) and as periodic
snapshots (labels `snapN`, `N` a monotonic-clock second), taken when a timer
returns more than 30 s after the previous snapshot. The pre-stage and
stage-end dumps reset the counters; periodic snapshots report totals since
the last dump.

- [counters-eager.stderr](counters-eager.stderr) and
  [counters-eager-1800.stderr](counters-eager-1800.stderr): instrumented
  without the BKR probe (no `implemented_by` on `Context.signQuery`);
  `functional eager 3` stopped by `SIGINT` at a 300 s and an 1800 s process
  cap ([run-counters.sh](run-counters.sh),
  [run-counters-1800.sh](run-counters-1800.sh)). Rows used: `r1`, final
  snapshots `snap23321` and `snap27390`.
- [probe-eager-r1.stderr](probe-eager-r1.stderr) and
  [probe-eager-r2.stderr](probe-eager-r2.stderr): timers plus probe,
  `functional eager 2` and `functional eager 3` with a 300 s cap
  ([run-probe.sh](run-probe.sh)). Rows used: `r1` and final snapshot
  `snap24592`.

In the probe runs the inclusive `bkrSign` total was about 2.5 times the
`bkrOriginal` total over completed calls, so
the probe files are used only for per-call splits and shares. In both
variants the `baseSign` timer serializes its argument before it starts, so
that serialization is charged to the enclosing timers, including BKR.

**Source path.**

1. `Element.ofPoly` (`HexRealClosure/Algebraic.lean:587` at `a3631743541c`) packs the result
   of each field operation that calls it: it reduces when permitted and
   computes the sign of the retained polynomial with `Context.signPoly`;
   `Element.ofPoly` uses that sign to detect zero and stores it with a nonzero
   representative. After `Context.queryPoly`,
   constants take the predecessor sign; other queries try
   `Context.intervalSign?`, then `Context.singleSign?`, then BKR.
2. The `r₀` defining polynomial `(X² − 2)((X − ε)² − 2)` has the two roots
   `−√2` and `ε − √2` in its open descriptor interval `(−91/64, −45/32)`
   (`rootCount = some 2`). No endpoint in `ℚ(ε)` separates them: it would lie
   between the two roots, so it would be finite with standard part `−√2`,
   while every finite element of `ℚ(ε)` has a rational standard part. So
   `Context.singleSign?` never applies at `r₀`, and every nonconstant query
   that the endpoint test does not decide goes to BKR sign determination
   through the prepared `QueryHandle`:
   `Context.signQuery` → `Descriptor.buildSignsFrom`
   (`HexSignDet/SelectedSigns.lean:192`) on the descriptor's four Thom
   queries plus the new query `q`. Every probed BKR call had these five
   queries. `r₁` has `rootCount = some 1`.
3. The singleton leaf for `q` dominates re-timed certificate construction
   in the sampled calls. Its rows `[0]`, `[1]`, `[2]` index the moments for
   `1`, `q` and `q²`, and the Tarski certificates use the corresponding
   reduced operands. For each nonconstant reduced operand `g`
   and head `p`, construction builds a Tarski query certificate from a signed
   remainder chain over `ℚ(ε)`: it takes the positive pseudo-remainder of
   `g·p′` modulo `p` and, when that is nonzero, continues from `p` and the
   normalized remainder
   (`HexSignDet/Produce.lean`, `HexRealRoots/SignedRemainderChain.lean`).
   `Replay.check` (`HexSignDet/Replay.lean`) then verifies the reductions,
   certificates, and system and rank evidence. Measured over the whole tree,
   construction and replay take about the same time.
4. At `r₁`, `queryPoly` pseudo-reduces inputs of degree at least two
   modulo the quadratic defining polynomial over the `r₀` field; the
   remainder can be constant. For a linear query, `intervalSign?` can call `rootSide` when the finite
   endpoint signs are strictly opposite. If `intervalSign?` returns `none`,
   `singleSign?` uses the prepared count-one Sturm query. These steps
   evaluate with `r₀` arithmetic, which returns to point 2.

**Accounting estimate.** Let `t` be the probe's mean time to construct one of
the two dominant certificates, re-timed with reductions already available.
Because whole-tree construction and replay took similar times in the probe,
doubling the construction cost of those two certificates gives a rough
per-call estimate `4t`, and `N · 4t` for `N` calls. This is an accounting
estimate for the sampled calls, not a prediction.

| | `r₁` stage | `r₂`, 300 s cap | `r₂`, 1800 s cap |
| --- | --- | --- | --- |
| `r₀` BKR calls `N`, total time (no probe) | 7, 3.52 s | 49, 257.0 s | 142, 1504.5 s |
| Cumulative mean time per BKR call (no probe) | 0.50 s | 5.2 s | 10.6 s |
| Unmodified producer per call (probe run) | 0.50 s (7 calls) | 5.57 s (19 calls) | not probed |
| Construction / replay check per call (probe run) | 0.245 s / 0.253 s (7) | 2.66 s / 2.80 s (20) | not probed |
| `q`, `q²` certificates: count, mean `t` | 14, 111 ms | 40, 1.31 s | not probed |
| Their share of re-timed moment time | 94% | 99.5% | not probed |
| `4t` against the producer mean | 0.44 s (89%) | 5.24 s (94%) | not probed |
| `baseSign@1` (serialized arguments to the base sign), mean (max) | 98 B (1331 B), 6979 calls | 122 B (5198 B), 26602 calls | 123 B (9772 B), 62312 calls |

These are unpaired comparisons of aggregates. At both `r₁` and `r₂`, `t`
comes from the probe run, and `N` and the observed total from the run without
the probe. At `r₂` the probe's `4t` uses 40
moments from 20 completed probe passes, while its producer mean uses 19
completed calls. Multiplied out, 7 × 0.44 s = 3.1 s against 3.52 s at `r₁`, and
49 × 5.24 s = 257 s against 257.0 s in the 300 s run. There `t` comes from the
probe run's depth-1 calls and `N` from the run without the probe, 18 of whose
49 calls are at depth 2, so the agreement does not validate `t` across runs
or depths. From `r₁` to the `r₂` window
the mean re-timed construction time `t` of the `q` and `q²` certificates grows 11.8×. Within `r₂` the cumulative mean
time per BKR call is 5.2 s at the final snapshot of the 300 s run and 10.6 s
at that of the 1800 s run. At depth 1, the mean serialized base-sign argument was
about 122–123 B, while the maximum rose from 5198 B to 9772 B. These arguments are
not all the operands of the certificate arithmetic and do not explain the
increase. These are observations on this tower. They do not measure chain
length or establish a trend for later levels. The number of `r₀` BKR calls
needed to finish `r₂` is not known, so the total `r₂` cost is not predicted.

**Phase attribution, `r₂`, final snapshot of the 1800 s run**
([counters-eager-1800.stderr](counters-eager-1800.stderr)):

| Timer | Calls | Time |
| --- | --- | --- |
| `signPoly@0` | 333 | 1505 s |
| ⤷ `intervalSign@1` | 112 | 619 s |
| ⤷ `queryPoly@1` | 334 | 478 s |
| ⤷ `bkrSign@1` | 72 | 408 s |
| ⤷ `singleSign@1` | 73 | under 1 ms |
| `bkrSign@2` (inside nested `signPoly@1`) | 70 | 1097 s |
| `inv@0`, including its own sign queries | 28 | 301 s |
| `polyMul@0` (product before `ofPoly` packing) | 163 | 77 s |
| `reduce@0` | 334 | 0.6 s |

The three largest child timer totals sum to 1505.050 s, close to the
1505.052 s logged by `signPoly@0`; a snapshot can include completed children
of calls still in progress. Completed BKR calls, 408.003 s + 1096.507 s = 1504.510 s, are about 84% of the 1800 s process cap.
As of the final retained snapshot, no timed `r₂` complete-root phase had
returned. The first timed phase after zero
extraction is Yun's squarefree decomposition
(`HexRealClosure/Yun.lean:188`), which starts with `gcd(f, f′)` over `r₁`
and continues with exact divisions and further gcds. It had not returned,
and the snapshots do not identify the active step. The 300 s run gives the
same picture ([counters-eager.stderr](counters-eager.stderr): `bkrSign` at
depths 1 and 2 total 257.0 s, about 86% of the 300 s cap, `inv@0` 151 s, `intervalSign@1` 69 s).
At `r₁` the 300 s run (stage 3.59 s) gives Yun 1.54 s, descriptor enumeration
1.03 s, frontier preparation 0.51 s, and refinement and bound finding each
under 1 ms. The 7 BKR calls take 3.52 s in total, overlapping these phases
and the work outside them.

**Changes considered.**

- *Reuse descriptor-only BKR work across queries.* `Replay.check` requires
  each internal node to split its query list as `take (n/2)` / `drop (n/2)`. With the
  descriptor's queries plus `q`, the candidates for reuse are subtrees without
  `q` and moments whose exponent on `q` is zero (`momCacheableNode` and
  `momSpineQZero` in the probe files). They are about 6% of the probe's re-timed
  certificate construction at `r₁` and 0.5% at `r₂`.
- *Adjoin by a factor containing the selected root.* For this input `X² − 2`
  is an explicit factor containing the selected root. Preparing that factor
  on the same interval would give `rootCount = some 1`. In general a suitable
  proper factor may be available from the input or found by a targeted split.
  A general factorization route over `ℚ(ε)` can clear denominators, take the
  primitive part in `X` and use bivariate integer factorization;
  `HexRealClosure` does not consume a library providing it. Specialization at
  `ε = 0` merges the two factors, `f(X, 0) = (X² − 2)²`, so it gives no coprime
  split to lift. From `r₁` on, factorization would be over algebraic
  extensions of `ℚ(ε)`.
- *Compute signs when they are needed, not in `Element.ofPoly`.* Deferring
  sign computation could reduce BKR calls if packing can still detect zero
  exactly. It is an open idea and has not been measured.

**Disposition.** Open finding. The eager profile attributes 1504.5 s to
completed `r₀` BKR calls during the unfinished `r₂` Yun phase. Probe
timings identify the `q` and `q²` Tarski moments as the dominant certificate
construction work in the sampled calls. The higher mean BKR time per call
and the cost to finish `r₂` remain unexplained. Clean-versus-eager timing and semantic agreement are established through
`r₁` only. The Phase-4 deep-tower requirement remains open.
