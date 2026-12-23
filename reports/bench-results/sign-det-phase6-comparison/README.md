# SignDet computational comparison

The current Phase-6 comparison runs main commit
`03c1bc44535e6596dfc6dbc9bbffcdd972dee01f` against the toolchain-matched
baseline `d67fba118d70fbb763782b2dcd5b814c2d922f15`. The interacting profile
passes. The primary profile flags seven parameterized workloads: `runMatrices`
and `runTree` at 128 are explained as allocator page churn introduced by
[#11750](https://github.com/kim-em/hex-dev/pull/11750), with no algorithmic
regression, and the other five crossed the threshold at isolated parameters with
no established cause. The cross-toolchain comparison at `5b4e41d` and the
earlier campaign remain below as evidence for their respective revisions.

## Current comparison

### Inputs

The collector `scripts/bench/sturm_regression.py` requires both arms to share
`lean-toolchain`, the LeanBench and Cli sources and the native harness pins. The
recorded baseline `61153ea57e` is on Lean v4.35.0-rc3 with LeanBench `8a37daf`,
so it cannot be paired with main under those guards, and it is not an ancestor
of main. The designated Phase 6 baseline is
`d67fba118d70fbb763782b2dcd5b814c2d922f15`, the v4.37.0 bump
([#11645](https://github.com/kim-em/hex-dev/pull/11645)) and the most recent
commit comparable with main on both the toolchain and the benchmark harness.
Its toolchain, LeanBench pin `6bec307b3` and registration sources equal those of
the candidate, main `03c1bc44535e6596dfc6dbc9bbffcdd972dee01f`. From
`03c1bc4453` to main `33c1fc80ed`, Lake target definitions changed, and
`bench/HexSignDet/Input.lean` gained an unsupported-parameter check. The check
runs during preparation, outside the timed body. Preparation can still affect
the heap layout the timed body sees.

| Binary | SHA-256 |
| --- | --- |
| Baseline `hexsigndet_bench` | `90c94e6e9aa27766123d077eefe6c8077ff7c06dea34bfc1b75ee8c1586184a5` |
| Baseline `hexsigndet_interacting_bench` | `6d87fd7935a0d4212e56e1e7b7517fd74669889fc6e31bd3878e71d819ebf7fa` |
| Candidate `hexsigndet_bench` | `e8d1ad23698027ec29977f0961d61efbd8be06eeaf6c6d478baeed712c9be56b` |
| Candidate `hexsigndet_interacting_bench` | `ed1d3421ba224810d12e37d6a3e236fa4add179d9275124d8d20a82368d09800` |
| Guard `hexsturm_compare_exports` | `3c3db5acbc7f23c1efe411730a5d9819561c3f31d0e9550c8becb0e740563b29` |

Both profiles passed their binding and correctness preflights. Each ran the
collector's four trial-major adjacent AB/BA blocks on one automatically leased
CPU, under a 32 GiB memory cap, with the pinned ten-percent guard. This README
records the summary; the raw exports are kept in scratch storage, not in the
repository. No candidate source, guard or tool source changed during either run.

### Result

The interacting profile passes: `depthOne` −0.5%, `depthTwo` −5.9%.

The primary profile completes all 31 timed workloads with no below-floor export
and reports outcome `regression`. Twenty-four workloads pass, including every
fixed, nested, shared-root and maximal workload and `Joint.runReduced`,
`Joint.runCheckDirect`, `Joint.runCheckReduced` and `Joint.runComparison`. The
guard flags seven parameterized workloads:

| Workload | Flagged parameter: guard change | Block ratios, candidate/baseline | Other parameters |
| --- | --- | --- | --- |
| `runMatrices` | 128: +37.4% | 1.41, 1.44, 1.32, 1.44 | 64 −2.7%, 256 −8.4%, 512–2048 −2.2% to −7.3% |
| `runTree` | 128: +13.3% | 1.11, 1.14, 1.13, 1.13 | 64–2048 within ±4.4% |
| `runSolvers` | 128: +14.9%; 512: +11.6% | 1.14, 1.16, 1.46, 1.03; 1.05, 1.17, 1.03, 1.07 | 64, 256, 1024, 2048 within ±4.1% |
| `Joint.runDirect` | 15: +11.2%; 31: +11.2% | 1.03, 1.02, 1.11, 1.20; 0.97, 1.03, 1.22, 1.20 | 63 −3.9%, 127 +6.8%, 255 +5.6% |
| `runQueries` | 256: +11.4%; 2048: +21.0% | 1.09, 1.18, 1.15, 0.74; 1.04, 1.28, 1.04, 1.23 | 1024 −16.9% (improvement); 64, 128, 512 within ±8.0% |
| `Joint.runCompletion` | 127: +11.2% | 1.14, 1.00, 1.00, 1.14 | 15, 31, 63, 255 within ±2.5% |
| `Height.runReduce` | 8192: +10.6% | 1.33, 0.71, 0.95, 1.31 | 16384 −13.5% and 262144 −14.3% (improvements); others within ±6.0% |

### The two parameter-128 flags

Only `runMatrices` and `runTree` at 128 agree across all four blocks. A paired
check of the same two frozen binaries reproduces both: four AB/BA rounds of the
full ladders give medians of 1.425 (1.38–1.58) and 1.091 (1.07–1.11) at 128,
and 0.97–1.05 at every other registered parameter.

The registered parameters are powers of two. `input s` builds its shared-entry
graph from two equal halves and returns `none` at any other size, so a timed body
run at such a size does no work (about 21 ns, result hash `0xb` or `0xd`). An
earlier reading of neighbouring sizes 96–192 as evidence of allocation or cache
aliasing used those empty runs and is withdrawn; `input` now panics on an unsupported
parameter: a `_child` run of `runTree` at 120 prints `PANIC at
Hex.SignDetBench.input HexSignDet.Input:98:4: Hex.SignDetBench.input: unsupported
parameter 120, needs a power of two`, and the run at 128 prints nothing.

`runMatrices` times `momentMatrix` (`Matrix.ofFn` over `entry` and `power` on
`Int`) and `matrixHash` over the prepared members. Their sources,
`HexSignDet/Matrix.lean`, `HexMatrix` and `bench/HexSignDet/Input.lean`, are
identical in both arms, and both arms return the same result hash and the same
`inspect` and `inspect-phases` inventories at every size.

### Hardware counters at 128

Prediction, recorded before the counts were read: if the parameter-128 changes
come from allocation or cache aliasing, the instructions retired per timed call
agree between the arms within about 1%, while cycles rise by about 40% for
`runMatrices` and about 10% for `runTree`. A larger instruction difference would
instead indicate additional work.

Per-call counts are the difference between a warm child process (probe calls and
a final batch of 2048 calls for `runMatrices`, 64 for `runTree`) and a cold one
(input preparation and one call), divided by the additional calls, from user-mode
`perf stat` counters. Two AB/BA rounds, each process on one automatically
selected CPU:

| Parameter 128, candidate/baseline | Instructions | Cycles | Cache references | Cache misses |
| --- | --- | --- | --- | --- |
| `runMatrices` | 1.3667, 1.3667 | 1.448, 1.419 | 1.149 | 1.296 |
| `runTree` | 1.0814, 1.0814 | 1.141, 1.102 | 1.343 | 1.145 |

The candidate retires 36.7% and 8.1% more instructions per timed call, and the
cycle increase follows the instruction increase. The aliasing prediction fails.

### Bisection

All seventeen commits between the arms that change the benchmark import cone are
on Lean v4.37.0. A plain binary search over them, with per-call instruction
ratios against the baseline at 128 (two rounds each):

| Commit | `runMatrices` | `runTree` | Verdict |
| --- | --- | --- | --- |
| `93a552d72f` ([#11749](https://github.com/kim-em/hex-dev/pull/11749)) | 1.3667, 1.3667 | 1.0814, 1.0814 | changed |
| `4c08c64b46` ([#11750](https://github.com/kim-em/hex-dev/pull/11750)) | 1.3401, 1.3667 | 1.0814, 1.0814 | changed |
| `bd2e86daa9` ([#11850](https://github.com/kim-em/hex-dev/pull/11850)) | 1.0000, 1.0000 | 1.0000, 1.0000 | unchanged |

The whole change enters with #11750, which makes `Sturm.normalize` return the
literal `C 1` or `C (-1)` for a nonzero constant instead of `scale c⁻¹ p`.
Every step returns the same result hashes and inventories.

### Attribution

Sampled user-mode instruction profiles (`perf record`, fixed period) of warm
child processes of `bd2e86daa9` and `4c08c64b46` at 128, two AB/BA rounds:

| Symbols | `runMatrices` share of the additional instructions | `runTree` share |
| --- | --- | --- |
| `mi_page_free_list_extend` | 16.3% | 11.9% |
| `mi_arenas_page_alloc_fresh` | 9.8% | 6.0% |
| `mi_bitmap_setN` | 9.5% | 6.6% |
| `mi_bbitmap_try_find_and_clear_generic` | 7.1% | 5.1% |
| `mi_page_queue_remove` | 6.7% | 3.8% |
| `_mi_page_retire` | 4.8% | 4.2% |
| other `mi_arena*`, `mi_page*`, `mi_bitmap*` | about 40% | about 25% |
| Lean and Hex code | within ±3% each | `Rat` and GMP arithmetic about +15% |

The `mi_*` page and arena routines retire almost no instructions in the
`bd2e86daa9` arm. `Sturm.normalize` is called only while `input` prepares the
fixture, outside the timed body, and accounts for at most 37 of about 200,000
samples per profile in either arm.

The allocator's own statistics (`MIMALLOC_SHOW_STATS=1`) count the pages it
allocates over a whole warm child process:

| Workload at 128 | `bd2e86daa9` pages | `4c08c64b46` pages | Additional instructions | Per page |
| --- | --- | --- | --- | --- |
| `runMatrices` | 268–302 | 2.6 M | 8.04 × 10⁹ | 3.09 k |
| `runTree` | 327–361 | 520.1 k | 1.55 × 10⁹ | 2.99 k |

Peak live pages are equal (110 and 109). In the `4c08c64b46` arm a small-object
page used by the timed body empties during each call, is returned to the arena,
and is allocated fresh, with its free list and bitmaps rebuilt, when its size
class is next needed. Each such page cycle costs about 3.0 k user instructions.
Disabling the allocator's periodic collection does not change the counts.

A confirmation variant of `4c08c64b46` heap-allocates the constant's coefficient
(`C ((±1) * (c * c⁻¹))`, equal to `C (±1)` over `Rat`); its generated code computes
the coefficient and the one-element array at run time. Whole warm child
processes, two rounds in the orders variant, `4c08c64b46`, `bd2e86daa9` and the
reverse, each on one automatically selected CPU, all with equal result hashes and
inventories:

| Workload at 128 | Arm | Instructions (two rounds) | Pages |
| --- | --- | --- | --- |
| `runMatrices` | `bd2e86daa9` | 23.709 × 10⁹, 23.709 × 10⁹ | 268 |
| `runMatrices` | `4c08c64b46` | 31.748 × 10⁹, 31.748 × 10⁹ | 2.6 M |
| `runMatrices` | variant | 30.881 × 10⁹, 30.881 × 10⁹ | 2.3 M |
| `runTree` | `bd2e86daa9` | 20.467 × 10⁹, 20.467 × 10⁹ | 327 |
| `runTree` | `4c08c64b46` | 22.020 × 10⁹, 22.020 × 10⁹ | 520.1 k |
| `runTree` | variant | 22.029 × 10⁹, 22.029 × 10⁹ | 520.1 k |

Heap-allocating the constant does not restore the baseline's page behaviour, so
the hypothesis that the fixture's former heap constants kept the page occupied is
refuted. The variant's `runMatrices` difference from `4c08c64b46`, 0.3 M fewer
pages and 0.867 × 10⁹ fewer instructions, is again about 2.9 k instructions per
page, consistent with the page-cycle cost above. The trigger is unknown. The
untested candidate is the in-place `scale c⁻¹ p` versus freeing and reallocating,
from #11750: on a size-one `p` the baseline's `scale c⁻¹ p` maps an unshared
array in place, while the literal path releases `p` and allocates a new array.

### Dispositions

| Workload | Disposition |
| --- | --- |
| `runMatrices` @128 | Explained: allocator page churn introduced by [#11750](https://github.com/kim-em/hex-dev/pull/11750), about 3.0 k user instructions per mimalloc page cycle (confirmed on three points: 3.09 k, 2.99 k, 2.9 k), no algorithmic regression. Trigger unknown; heap-constant hypothesis refuted (objdump plus heap-allocated variant); untested candidate: the in-place `scale c⁻¹ p` versus freeing and reallocating, from #11750. Timed source and output are unchanged. The declared Θ(s·(log₂ s + 1)) model check passes in all four blocks (β −0.032, −0.064, −0.048, −0.067; tolerance 0.15). |
| `runTree` @128 | Explained: the same allocator page churn introduced by #11750, no algorithmic regression; same trigger status as `runMatrices`. The candidate's declared-model verdict is inconclusive in all four blocks (β −0.151 to −0.176; tolerance 0.15). |
| `runSolvers`, `Joint.runDirect`, `runQueries`, `Joint.runCompletion`, `Height.runReduce` | Crossed the threshold at isolated parameters, with block ratios that vary in sign or size and neighbouring parameters that are stable or improved; no cause is established. |

### Known limit: layout-sensitive allocator page churn

The mimalloc allocator returns an emptied small-object page to its arena and
allocates a fresh page when that size class is next needed. When a computation's
allocate-and-free pattern empties a page and refills it on every repetition,
each repetition pays about 3.0 k additional user instructions per page cycle.
Whether a page empties depends on the heap layout left by earlier allocations,
so an unchanged computation can move between the two regimes after an unrelated
change to how its inputs were built. This is a property of the allocator under
that access pattern, and it can affect any caller with a similar pattern, not
only these benchmarks. At n=128 it adds 36.7% to the retired user instructions
per call of `runMatrices` and 8.1% to those of `runTree`; the paired recheck
found ratios of 0.97–1.05 at the other registered parameters.

## Cross-toolchain comparison at 5b4e41d

[`main-5b4e41d-v1`](main-5b4e41d-v1/) retains every export, raw stream, guard
report and run context, with a [primary](main-5b4e41d-v1/primary/manifest.json),
[interacting](main-5b4e41d-v1/interacting/manifest.json) and
[bisection](main-5b4e41d-v1/bisect/manifest.json) manifest, and the
[collector and launch scripts](main-5b4e41d-v1/tools/).

### Baseline and binaries

No benchmark baseline is tagged. `61153ea57` is the earlier campaign's
committed primary baseline; it is not an ancestor of main. That campaign's
interacting baseline `bfa40a88c` is not on main's history either, so both
profiles here use `61153ea57`.

The baseline was built from `61153ea57` plus one build fix: the
`#define _GNU_SOURCE` that [#11061](https://github.com/kim-em/hex-dev/pull/11061)
added to `HexLLL/ffi/lean_hexlll_provider.c`, without which that commit does not
compile on the current host (`RTLD_DEFAULT` undeclared). No other source
differs. The candidate binaries were rebuilt from a clean checkout of
`5b4e41d98` and are byte-identical to the measured ones.

| Binary | SHA-256 |
| --- | --- |
| Baseline `hexsigndet_bench` | `3ca7641c6d0a921bcbf675c5923df5bec1b5fed3410a0e724c08e6c362c7add9` |
| Baseline `hexsigndet_interacting_bench` | `c0d6fc06dfe4cc65650ed41a76ee9b600403b75917c955421b2203ea0db0231b` |
| Candidate `hexsigndet_bench` | `604b7f7df5f57a88f9542f37dcbf6c271ac1aec8c0bca0b4e96acb93bd8d5070` |
| Candidate `hexsigndet_interacting_bench` | `ace95ac5ebd3bfa333fd8ff9fa536b51c3f9068207cbde8319d8f0539caaacc2` |
| Guard `hexsturm_compare_exports` | `1219d2be0c06d3729e657a980c6e4ff1256f228ecbbe5dc145075e733668e5e7` |

The guard is built at `5b4e41d98` from
`bench/HexSturm/CompareExports.lean`, byte-identical to the earlier campaign's
comparator source. The LeanBench pin moved from `8a37daf10` to `6bec307b3`
between the arms; the only change is the `LEAN_BENCH_HOST` hostname override,
so statistics and comparison are unchanged. The baseline predates the override
and records the host name; the archive replaces every recorded host name with
`shared-host`, and the manifests bind the redacted bytes.

From `5b4e41d98` to main `04d851bef`, the benchmark import cone changes only
docstrings in `HexRank/{Cert,Produce,Reduce,ReduceImpl}.lean` and the umbrella's
removal of the two deleted `Dependencies` modules. Those changes do not warrant
new measurements.

### Protocol

Each job runs on one automatically leased CPU (180, 183, 184, 186 and 187). Four
trial-major blocks alternate baseline-first and candidate-first order per
workload. Parameterized workloads use one outer trial per export; the four
floor-filtered workloads (`Height.runReduce`, `Height.runCheck`,
`runSmallReduced`, `runSmallFull`) use the matched 2.25-second inner-work
target in both arms. Both arms pass `verify` first. The pinned guard compares
the four exports per arm under the unchanged ten-percent rule. The five jobs
started together on December 16 at 09:01 UTC; the last ended at 18:37 UTC.
Every completed observation is retained.

### Joint workloads

| Workload | Parameter | Baseline s/call | Candidate s/call | Change | Guard |
| --- | ---: | ---: | ---: | ---: | --- |
| `Joint.runComparison` | 127 | 386.216 | 400.497 | +3.70% | Pass |
| `Joint.runComparison` | 255 | 2,978.369 | 3,038.164 | +2.01% | Pass |
| `Joint.runDirect` | 127 | 200.509 | 201.107 | +0.30% | Pass |
| `Joint.runDirect` | 255 | 1,611.481 | 1,648.982 | +2.33% | Pass |
| `Joint.runCheckReduced` | 127 | 81.227 | 85.830 | +5.67% | Pass |
| `Joint.runCheckReduced` | 255 | 629.612 | 666.036 | +5.79% | Pass |
| `Joint.runReduced` | 127 | 173.874 | 182.057 | +4.71% | Pass |
| `Joint.runReduced` | 255 | 1,377.325 | 1,438.112 | +4.41% | Pass |
| `Joint.runCheckDirect` | 127 | 92.415 | 95.104 | +2.91% | Pass |
| `Joint.runCheckDirect` | 255 | 737.755 | 751.132 | +1.81% | Pass |

Smaller parameters (15, 31, 63) pass in every joint workload, as does
`Joint.runCompletion`. The earlier campaign's two flags, direct checking at 127
and reduced production at 255, are +2.91% and +4.41%. No block shows the
two-fold outliers recorded there.

### Other workloads

The interacting workloads pass: `depthOne` −13.00% and `depthTwo` +4.05%. The
six fixed maximal and shared-root workloads pass, between −4.94% and −1.13%.
`runProduce`, `runDirect`, `runTree`, `runGraph`, `runProducts`, both small
solver workloads, `NestedSigns.runSign` and the four `NestedTables` workloads
pass at every parameter.

The guard flags these parameters:

| Workload | Flagged parameters (change) |
| --- | --- |
| `runMatrices` | 64 (+22.8%), 128 (+24.0%), 256 (+19.2%), 512 (+21.1%), 1024 (+17.5%) |
| `runQueries` | 64 (+34.5%), 256 (+16.4%), 512 (+11.8%), 1024 (+14.8%), 2048 (+12.9%) |
| `runSolvers` | 64 (+14.6%), 512 (+10.5%) |
| `runSigns` | 64 (+10.4%), 128 (+10.2%) |
| `Height.runReduce` | 8192 (+34.3%), 32768 (+13.6%) |
| `Height.runCheck` | 8192 (+12.8%), 16384 (+12.8%), 32768 (+11.1%) |
| `MaximalMatrix.runTensorCheck` | 243 (+13.2%) |

## Bisection

Four chained pairs cover baseline to candidate, each built at an exact commit
and measured like the primary run on its own leased CPU, with the flagged
workloads:

| Pair | Arms | Step |
| --- | --- | --- |
| 1 | `61153ea57` → `46a8c4e34` | Source changes on v4.35.0-rc3 |
| 2 | `46a8c4e34` → `d4aeb8684` | v4.35.0 and v4.36.0 bumps with source changes |
| 3 | `d4aeb8684` → `e7109d516` | The single commit [#11104](https://github.com/kim-em/hex-dev/pull/11104), v4.36.0 to v4.37.0-rc2 |
| 4 | `e7109d516` → `5b4e41d98` | Source changes on v4.37.0-rc2 |

One unchanged rerun of the five inconclusive workloads repeated all four pairs
and added the direct baseline–candidate pair (`rerun-0`). No further runs were
made. Percentages below are per parameter in ascending order.

**`runMatrices`: attributed to #11104.** Pairs 1, 2 and 4 pass (all within
+8.6%). Pair 3 flags every parameter: +22.2, +26.2, +21.3, +20.1, +16.6,
+12.2%. The product of the four pairs, +14.6, +24.8, +18.7, +20.6, +13.1,
+19.1%, agrees with the direct run. `runMatrices` times `momentMatrix`
(`HexSignDet/Matrix.lean`) and its hash. In #11104 the only changes to
`HexSignDet` or `HexMatrix` are one proof rewrite and axiom-list
`#guard_msgs`; no executable code on this path changes. The change is accepted
as toolchain-attributable. The end-to-end workloads above do not show it.

**`runQueries`: reproduced, not localized.** The direct comparison flags it in
both rounds: +34.5, −4.3, +16.4, +11.8, +14.8, +12.9%, then +23.2, +12.6,
+24.2, +11.7, +9.8, −1.0%. Pair 1 passes in both rounds (within ±1.9% on
rerun). Pairs 2–4 show isolated 12–27% flags that do not recur at the same
parameters, with −9 to −21% elsewhere, and their products (+9.4, +25.4,
−21.5, −17.7, −10.3, +9.8%; then −4.7, +28.5, +57.7, −25.6, −9.6, −9.9%) do
not reproduce the direct result. After `46a8c4e34`, the only changes in its
import cone are the new, uncalled `HexPoly/Tick.lean`, the replacement of
`HexBasic`'s `Vector.modify` by core's (used only by `HexMatrix`), docstrings,
`#guard_msgs` and proofs. The executable source of `Sturm.certifyPrepared`
and its callees is unchanged in this repository, so the offset cannot be
attributed to source here.

**`runSigns`: reproducible below the threshold.** Pair 4 gives +9.2, +9.1,
+6.1, +3.7, +4.5, +2.2%, then +8.4, +9.5, +7.2, +3.7, +3.9, +2.6%; pairs 1–3
are flat apart from single values at 2048. The direct rerun passes at +3.7 to
+9.5%. Pair 4's only import-cone change is the uncalled `HexPoly.Tick`.

**`runSolvers` and `Height`: inconclusive.** The `runSolvers` flags move
between parameters and pairs (2048 in pairs 2 and 3; 64 in rerun pair 2; 1024
in the direct rerun). Every `Height` flag in both rounds falls between 8192 and
32768 and changes sign between pairs. For example, `runCheck` at 8192 is
+34.5/+31.6% in pair 2 but −24.7/−11.8% in pair 3. From 65536 upward every pair
and the direct run agree within 8%, mostly within 2%.

**`MaximalMatrix.runTensorCheck`.** The flag at 243 is not reproduced: every
pair is within +4.7% and the product is −0.2%.

### Archive checks

Each manifest binds the compressed and the redacted original bytes. From the
repository root:

```sh
python3 - <<'PY'
from pathlib import Path
import gzip, hashlib, json
root = Path('reports/bench-results/sign-det-phase6-comparison/main-5b4e41d-v1')
for part in ('primary', 'interacting', 'bisect'):
    manifest = json.loads((root / part / 'manifest.json').read_text())
    for item in manifest['files']:
        encoded = (root / part / item['path']).read_bytes()
        assert hashlib.sha256(encoded).hexdigest() == item['gzip_sha256']
        raw = gzip.decompress(encoded)
        assert len(raw) == item['raw_bytes']
        assert hashlib.sha256(raw).hexdigest() == item['raw_sha256']
    print(part, len(manifest['files']), 'bindings pass')
PY
```

Each guard verdict is `guard-<i>.json.gz` beside its exports. Decompressed,
`tools/bis_summary.py DIR...` prints the per-parameter changes and the chained
product over the given pair directories.

## Earlier campaign

The campaign below compared candidate `560daa57dc04d54e59faaaf60327733194bfbc92`
and reported two regressions, direct joint checking at 127 and reduced joint
production at 255. Its records are unchanged.

### Inputs and scope

The candidate is `560daa57dc04d54e59faaaf60327733194bfbc92`, retained by
`audit/issue-10575-sign-det-integrated-candidate-v1`. It combines the reviewed
declaration/API changes, fixed-result checker, five expected-hash controls and
collector. All those changes are merged through
`8572e4a1e5bc03c51438decb8ea796cfe118abad`. The primary and interacting native
import closures have respectively 188 and 175 monorepo files; every one is
byte-identical on that main commit. The remaining source differences include original-input algebraic adapter
modules, companion proof helpers, their conformance/CI controls and documentation. Dependency pins and native build
settings are unchanged. The retained
[source reconciliation](integrated-main-native-reconciliation-v1.json) lists
all changed paths; each archived candidate-source inventory supplies the exact
native closure paths and resolver hash. The Lake changes add algebraic adapter
modules and proof/conformance targets.

The baselines are fresh builds of unmodified committed sources:

| Profile | Baseline source | Candidate executable SHA-256 |
| --- | --- | --- |
| Primary | `61153ea57efbef51a909cead7d0cd4e6be679541` | `b5fa5cfed9ad0b046e1205512ba5e2af2f2d21bd29c840556d2fc8859af359b2` |
| Interacting | `bfa40a88c88b332c4f97f071f054a3814b4724d4` | `8adf0a849291f9cfcf8eee8f31bbeef9eb1a2111560fd06761a9b32581dad3a9` |

The reconstructed binaries differ from the original retained binaries. Their
complete source/pin inventories describe these fresh builds; they do not
reconstruct unrecorded original inputs or original timings. All three campaigns use
the pinned LeanBench comparison and its ten-percent rule, with automatically
leased CPUs on the shared host. Every completed observation is retained.

The primary selection contains all 25 parameterized and six fixed timing
workloads; three tiny reference solves are correctness controls only. The
interacting selection contains both fixed workloads. Four trial-major adjacent
AB/BA/AB/BA blocks were specified. The original primary and interacting
campaigns use their original ladders, repeats, targets, floors and deadlines.
The resolution campaign preserves those settings except for its four matched
inner-work targets, as detailed below. The archived in-run native verifications
pass before timing. Separate source
preflights also passed; their output directories remain local and are not part
of this archive.

### Primary stopped attempt

[`initial-capture`](initial-capture/manifest.json) retains the entire output
directory, including the decision, source inventories, native verification,
both first-pair exports, raw stdout/stderr and terminal context. Only the first
block of `Hex.SignDetBench.Height.runCheck` was measured. Each arm completed
all seven parameters, 8192 through 524288, and the answer hashes match.

The baseline measured a spawn floor of 57.392388 ms, with six of seven rows
eligible; its 16384 row was below floor. The candidate's measured spawn floor
was 113.739337 ms. Its declared multiplier
of ten therefore required about 1.137 seconds per measurement. All seven
measurements took between 0.552 and 0.959 seconds and were marked below floor.
The per-call times in the two arms differ by less than 0.6%. LeanBench measures
the spawn floor with one child launch per export, so the two floor probes
changed eligibility despite similar workload timings. Both arms retain the
same one-second inner-work target and multiplier; the baseline's missing row
alone would also prevent a complete native comparison pass. No causal claim
about host activity or a workload regression follows from these observations.

The pinned runner exported the candidate rows and returned 2, documenting that it had zero
verdict-eligible rows. This is insufficient timing resolution, with no observed
arithmetic or hash failure. It is not a performance pass or a regression finding.

The collector treated every nonzero runner exit as fatal. Consequently the
campaign's terminal status is `failed`; it is not a completed inconclusive
campaign and is **not eligible for the existing unchanged-rerun allowance**.
Its consumed reservation, original decision and captures remain untouched.
That attempt was not restarted and its reservation was not reset.

The collector now recognizes this specific complete below-floor export and
retains it for the existing native checker. Failed/unhashed/truncated exports
and other nonzero exits still stop collection. The checker still requires every
declared parameter and all four eligible source trials. Retaining below-floor
rows cannot make this attempted comparison pass. The correction supplies no
permission to reset an already consumed attempt. It applies to future bound
collector sources, not to the immutable candidate used in this capture.

The [matched resolution protocol](resolution-protocol.md) specifies one separately
authenticated increase of the inner-work target for both unchanged source arms.
Its [proposal](resolution-proposal.json) binds this original failure and both
exports. The completed campaign below uses that separate resolution reservation;
it is not an unchanged retry of the stopped attempt.

### Complete primary resolution result

[`resolution-complete-v1`](resolution-complete-v1/manifest.json) retains all
849 capture files and the consumed resolution reservation, with compressed and
original-byte bindings. The collector source is
`199ee1a9179aeee0506551b5a365dbe138278f0b`, retained by
`audit/issue-10575-sign-det-resolution-input-v1`. The source arms and checker
are unchanged from the original primary campaign. Only the four named
floor-filtered workloads use the matched 2.25-second targets specified by the
protocol; all other workload settings remain unchanged. The archived decision's
generic schedule wording says original inner targets are unchanged; its explicit
`resolution_protocol` supplies these four overrides. The immutable decision is
retained as collected.

The [collection-precondition record](collector-precondition.json) binds the
required collector PR [#10945](https://github.com/kim-em/hex-dev/pull/10945):
its exact-head CI completed successfully on October 15 at 20:05:58 UTC, and
its merge followed at 20:08:01 UTC. The first timed export is dated October 16
at 02:09:33 UTC. All 188 recorded monorepo native inputs match that merge.
This is distinct from the resolution collector/protocol PR
[#10959](https://github.com/kim-em/hex-dev/pull/10959), which merged at
04:08:08 UTC after collection started. Its four executed tool-source hashes
match tooling freeze `199ee1a9179aeee0506551b5a365dbe138278f0b`; its exact-head
CI completed at 03:49:23 UTC, also after collection started. Thus the executed
resolution changes had not completed CI when timing began. The bound decision
names #10945, not #10959, as its before-collection merge precondition.

The run completes 248 source exports: 31 workloads × four blocks × two arms,
in adjacent AB/BA/AB/BA order on automatically leased CPU 23. Both native
preflights cover the 31 timed workloads and three correctness-only references.
All timed rows succeed with matching answer hashes. Final candidate-source,
helper, collector and checker integrity checks pass; both executable hashes are
unchanged. The collector does not recheck baseline source files at the end. The terminal outcome
is `regression`, not failed collection or insufficient timing resolution.

| Workload | Parameter | Baseline median ns/call | Candidate median ns/call | Change | Native result |
| --- | ---: | ---: | ---: | ---: | --- |
| `Joint.runCheckDirect` | 127 | 53,490,330,879.5 | 66,908,931,470 | +25.086030% | Regression |
| `Joint.runReduced` | 255 | 794,628,001,023.5 | 1,101,601,341,997 | +38.631075% | Regression |

For parameterized workloads the pinned checker averages the two middle values
of the four pooled observations. Fixed workloads use the upper-middle value.
Both use the unchanged ten-percent rule. The immutable decision's generic
upper-middle median wording describes the fixed path; the parameterized path
uses the pinned comparator's mean-of-middle-two rule.
Every other workload passes its full ladder or fixed comparison. The retained
[untimed native replay](native-replay-v1/manifest.json) rebuilds the comparator
from the same eleven hash-bound source inputs and pinned toolchain. Its build
log, executable hashing command and output, commands, all 31 reports, raw streams and exit codes
are archived. Every JSON report is byte-identical to the collected report;
the outcome remains 29 passing workloads and two regressions. The rebuilt checker's computed SHA-256 matches the historical checker's hash.
This identity and all report hashes are retained. The replay runs no benchmark
and collects no new timings.

The raw per-call seconds at the two flagged parameters vary across blocks:

| Block | Direct baseline | Direct candidate | Reduced baseline | Reduced candidate |
| ---: | ---: | ---: | ---: | ---: |
| 0 | 53.872245329 | 79.006739898 | 791.031277123 | 786.108784330 |
| 1 | 53.273237019 | 110.636285053 | 798.224724924 | 1,828.739953414 |
| 2 | 53.161157650 | 54.811123042 | 776.104551960 | 1,324.823202195 |
| 3 | 53.707424740 | 54.237685017 | 1,132.217426261 | 878.379481799 |

Variation also occurs in the baseline at smaller `runReduced` parameters in
block 1. The flags do not grow with parameter size: direct checking at 255 is
+1.132235%, while reduced production at 127 is −0.072646%.
All observations remain in the verdict. Recorded host load and memory provide
context; they do not justify removing samples or attributing the findings to
host activity. A source cause has not been established. Both findings remain
open for investigation. No unchanged retry or phase promotion follows from
this result.

### Interacting result

[`interacting-complete-v1`](interacting-complete-v1/manifest.json) retains all
16 parent exports and raw streams, both native checker reports and terminal
context. This was its first attempt, executed after the primary process exited;
it does not retry the primary selection.

| Workload | Baseline median ns/call | Candidate median ns/call | Change | Native result |
| --- | ---: | ---: | ---: | --- |
| `depthOne` | 5,798,810 | 5,707,137 | −1.580893% | Pass |
| `depthTwo` | 27,981,454 | 26,128,237 | −6.623019% | Pass |

The native checker computes the integer per-call, upper-middle pooled median
from the original fixed repeats. Each export has one repeat, so each pooled
median has four observations per arm. Both reports contain zero regressions. The
final source, tool, helper, executable and checker integrity checks pass.
These are observations on this host, without a general speedup claim.

### Archive checks (earlier campaign)

Each manifest binds both compressed and original bytes. From the repository root:

```sh
python3 - <<'PY'
from pathlib import Path
import gzip, hashlib, json
root = Path('reports/bench-results/sign-det-phase6-comparison')
for directory in ('initial-capture', 'interacting-complete-v1',
                  'resolution-complete-v1', 'native-replay-v1'):
    archive = root / directory
    manifest = json.loads((archive / 'manifest.json').read_text())
    for item in manifest['files']:
        encoded = (archive / item['path']).read_bytes()
        assert hashlib.sha256(encoded).hexdigest() == item['gzip_sha256']
        raw = gzip.decompress(encoded)
        assert len(raw) == item['raw_bytes']
        assert hashlib.sha256(raw).hexdigest() == item['raw_sha256']
    print(directory, len(manifest['files']), 'bindings pass')
PY
python3 scripts/bench/test_sturm_regression.py
```

The actual stopped export is a regression-test fixture for exit-2 handling.
The tests also refuse failed, truncated, malformed, unhashed and wrong-subject
exports and exercise completion of all simulated blocks with a stub checker returning
2. The existing `ExportGuardTest.test_all_source_trials_below_floor` in
`scripts/bench/test_sturm_compare_exports.py` separately checks that the actual
compiled checker returns 2 on below-floor rows. An inconsistent checker pass is
also refused by the collector. These controls collect no benchmark measurements.

The two flags in this campaign had no confirmed source cause; the
[current comparison](#current-comparison) supplies the Phase 6 evidence.
