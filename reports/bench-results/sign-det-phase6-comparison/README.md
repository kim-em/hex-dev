# SignDet computational comparison

The current Phase-6 comparison runs main commit
`5b4e41d98b41b5d6e3fc704810be665598c07bc7` against
`61153ea57efbef51a909cead7d0cd4e6be679541` and completes all 31 primary and
both interacting workloads. All five joint workloads pass, including the two
parameters flagged by the earlier campaign. The guard flags four phase
microbenchmarks and one maximal-matrix parameter. Paired bisection attributes
`runMatrices` to the toolchain bump; `runQueries` is a reproduced direct
regression that the pairs do not localize; the other flags are inconclusive or
below the threshold on rerun. The earlier campaign is retained below unchanged.

## Current comparison

[`main-5b4e41d-v1`](main-5b4e41d-v1/) retains every export, raw stream, guard
report and run context, with a [primary](main-5b4e41d-v1/primary/manifest.json),
[interacting](main-5b4e41d-v1/interacting/manifest.json) and
[bisection](main-5b4e41d-v1/bisect/manifest.json) manifest, and the
[collector and launch scripts](main-5b4e41d-v1/tools/).

### Baseline and binaries

No benchmark baseline is tagged. `61153ea57` is the most recent committed
baseline on main, the case [Phase 6](../../../PLAN/Phase6.md#exit-criteria)
provides for before any release is tagged. It is the earlier campaign's
primary baseline. That campaign's interacting baseline `bfa40a88c` is not on
main's history, so both profiles here use `61153ea57`.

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

The unresolved requirements are investigation and resolution of the two primary
regression findings, followed by the applicable final computational acceptance.
No library phase or publication eligibility is advanced by these results.
