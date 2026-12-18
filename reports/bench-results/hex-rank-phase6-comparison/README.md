# HexRank Phase-6 regression comparison

This directory holds the Phase-6 performance regression check for `HexRank`
([PLAN/Phase6.md](../../../PLAN/Phase6.md)): fresh builds of the most recent
committed benchmark baseline and of the current source, measured in adjacent
arms on the shared host.

## Arms

- Baseline: `hexrank_bench` built from `8b129a0ff` (#10584), the merged
  revision that completed the work measured in
  [hex-rank-10352](../hex-rank-10352/). Those measurements used frozen
  reconstructions of earlier revisions, listed in
  [reports/hex-rank-performance.md](../../hex-rank-performance.md). The
  baseline is built with its own pinned toolchain
  (Lean 4.35.0-rc3). That source's `HexLLL/ffi/lean_hexlll_provider.c` needs
  the five-line `_GNU_SOURCE` guard from `78e6fdbab` (#11061) to compile on
  this host; it was added, uncommitted, to the baseline build only.
- Candidate: `hexrank_bench` built from `9486e4a75` (Lean 4.37.0-rc2). The
  results describe this revision; later HexRank changes on main are not
  covered by this record.

Each arm is identified by the SHA-256 of its frozen executable, recorded in
`binaries.json`. The `env.git_commit` field of a lean-bench export is the
commit of the run's working directory, not of the executable.

## Selection

Every registration of `hexrank_bench` except the external-comparator anchors
(tag `external`): 266 of 447, listed in [names.txt](names.txt). No
registration is excluded for cost.

## Schedule

`scripts/bench/phase6_compare.py collect --blocks 2`. For each registration
the two arms run adjacently in two blocks, AB then BA; each arm is one
ordinary `run` with its declared configuration, pinned with `taskset` to one
leased CPU on NUMA node 1. The registrations are split round-robin into
shards, one shard per leased CPU; the shard files and the CPU list are
retained with the results. Both arms run the lean-bench revision pinned in
their own `lake-manifest.json`: `8a37daf107` at the baseline and `6bec307b3c`
at the candidate. Both report `lean_bench_version` 0.1.0. Every completed export, stdout and stderr
is retained, with the host name and home directories scrubbed. Nothing is
discarded or retried by the collector. An earlier four-block collection was
stopped for cost; its completed runs are retained under `stopped-four-block/`.

## Verdict rule

Fixed before the results were examined. Per parameter, with a valid
per-call median in both arms of both blocks, the paired ratio is
candidate/baseline:

- regression: both ratios exceed 1.10 (lean-bench's ten-percent threshold);
- inconclusive: exactly one ratio exceeds 1.10;
- pass: otherwise.

A registration's verdict is the first that applies of: `invalid`, when an
arm exits nonzero, has a failed or budget-truncated row, fails its declared
expected hash, lacks the registration, has no row for a parameter its
declared schedule lists, or (for a fixed-input registration) reports repeat
runs whose result hashes disagree; `regression`, when any compared parameter regresses;
`incomplete`, when a parameter lacks a pair in either block or no parameter is
compared; `inconclusive`, when any compared parameter is inconclusive; and
`pass`. Parameters measured but excluded from lean-bench's verdict in
every run (below the signal floor or warm-up) are listed per registration as
`excluded_params`; they are not compared.

An inconclusive registration gets one unchanged rerun, a fresh two-block
collection of that registration alone. Its final disposition is the rerun's
verdict when the rerun passes or regresses; a registration inconclusive in both
collections is reported as inconclusive and attributed like a regression. Both
collections are retained and reported. Result-hash differences between
the two arms are reported per parameter and each is explained; they do not change the
timing verdict. Every regression is attributed before Phase 6 is claimed.

Attribution collections run the same collector between adjacent commits. The
two-block ones apply the rule above. Those marked four-block use
`--blocks 4` (AB, BA, AB, BA), and a parameter is judged on its four paired
ratios: regression if the median ratio exceeds 1.10 and at least three of the
four do; inconclusive if the median exceeds 1.10 otherwise; pass otherwise.
The campaign used two blocks. The four-block collections came later, and a
two-block result they did not reproduce is kept and reported as such.

Registrations too fast for child-process measurement at the default signal
floor (lean-bench reports "zero verdict-eligible rows") come out invalid or
incomplete. The layout, fixed-floor and open-name collections pass
`--signal-floor-multiplier 1.0`, which keeps those rows. The raised-cap
collection passes `--max-seconds-per-call 1800 --repeats 1` instead.

## Arms used for attribution

`binaries.json` lists every executable with its commit, toolchain and SHA-256.
Base and candidate are 956 commits apart, and the span crosses three toolchain
bumps. The intermediate arms split it at each bump:

| arm | commit | Lean | relation |
|---|---|---|---|
| base | `8b129a0ff5` | v4.35.0-rc3 | campaign baseline |
| x1 | `46a8c4e34e` | v4.35.0-rc3 | 637 commits after base; parent of x2 |
| x2 | `54b75978a3` | v4.35.0 | #11137, the v4.35.0 bump |
| y1 | `7989f38a69` | v4.35.0 | 85 commits after x2; parent of y2 |
| y2 | `ae6f5a5553` | v4.36.0 | #11170, the v4.36.0 bump |
| y3 | `d4aeb86844` | v4.36.0 | 25 commits after y2; parent of y4. Its `hexrank_bench` is byte-identical to y2's, so y2→y3 is not measured |
| y4 | `e7109d516f` | v4.37.0-rc2 | #11104, the v4.37.0-rc2 bump |
| candidate | `9486e4a757` | v4.37.0-rc2 | 206 commits after y4 |

## Results

The campaign (two blocks, [campaign/](campaign/)) covered 266 registrations:

| verdict | count |
|---|---|
| pass | 207 |
| regression | 30 |
| inconclusive | 7 |
| incomplete | 16 |
| invalid | 6 |

No result hash differs between the arms. The 7 inconclusive registrations got
their one rerun ([rerun/](rerun/)): 1 passes, 4 stay inconclusive, 1 regresses
(`Comparison.Int.Dense.native128`, 1.41/1.37) and 1 is incomplete
(`runRankCertLowRank2At64`). The 59 registrations without a campaign pass all
went to attribution ([attribution/nonpass.txt](attribution/nonpass.txt)),
including the one whose rerun passed (`Comparison.Int.DeficientHalf.native192`).
The fixed-floor selection is the 22 invalid or incomplete campaign
registrations, plus `runRankCertLowRank2At64`: inconclusive in the campaign
(compared at parameter 16 only), incomplete in its rerun. They are listed in
[fixed-floor/names.txt](fixed-floor/names.txt).

Every one of the 59 has a disposition (table below):

| disposition | count |
|---|---|
| toolchain, Lean v4.36.0 (below) | 39 |
| pass at base→candidate with signal floor 1.0 ([fixed-floor/](fixed-floor/)) | 16 |
| pass at base→candidate in four blocks ([attribution/open-four-block/](attribution/open-four-block/)) | 2 |
| not measured at the configured 120 s per-call cap in any arm (#11734) | 2 |

## Attribution

### Splitting the span

Eight registrations representative of the regressions were bisected first, in
two blocks, over base→x1, x1→x2 and x2→candidate
([attribution/two-block/](attribution/two-block/)). The regressions all sit in
x2→candidate, so that span was split at its two toolchain bumps, first in two
blocks ([attribution/two-block-toolchain/](attribution/two-block-toolchain/))
and then in four ([attribution/four-block-toolchain/](attribution/four-block-toolchain/)).
Each cell gives the registration's verdict and the paired ratios of its worst
parameter with that verdict: for a regression, the regressing parameter with the
largest median. Ratios are the four-decimal values in `analysis.json`.

two-block, base→x1→x2→candidate

| registration | base→x1 | x1→x2 | x2→candidate |
|---|---|---|---|
| `Comparison.Int.DeficientMinusOne.native96` | pass 0.9802/0.9825 | pass 1.0417/1.0125 | pass 1.0207/1.0226 |
| `Comparison.Int.DeficientMinusOne.native128` | pass 0.9961/0.9970 | pass 0.9999/1.0077 | inconclusive 1.2666/1.0096 |
| `Comparison.Int.DeficientHalfShifted.native256` | pass 0.9863/0.9932 | pass 0.5039/1.0055 | inconclusive 1.2475/0.9801 |
| `Comparison.Int.Dense.native128` | pass 1.0283/0.9963 | inconclusive 1.0129/1.9765 | inconclusive 1.0486/1.3016 |
| `runCheckRankDeficientMinusOne` | incomplete | incomplete | regression 1.4658/1.2741@256 |
| `Certify.lowRank2At64` | incomplete | invalid | regression 1.2112/1.2921@24 |
| `runRowReduceLowRank2At64` | incomplete | incomplete | regression 1.5435/4.3241@64 |
| `Certify.dense` | incomplete | incomplete | regression 1.4931/1.4386@16 |

two-block toolchain split

| registration | x2→y1 | y1→y2 | y3→y4 | y4→candidate |
|---|---|---|---|---|
| `Comparison.Int.DeficientMinusOne.native96` | pass 0.9860/0.9744 | regression 1.3295/1.2956 | pass 0.7697/0.9922 | pass 1.0292/1.0069 |
| `Comparison.Int.DeficientMinusOne.native128` | pass 0.9988/0.9628 | regression 1.2396/1.2393 | inconclusive 1.2457/0.8082 | pass 0.9908/1.0156 |
| `Comparison.Int.DeficientHalfShifted.native256` | pass 1.0158/1.0383 | regression 1.2874/1.2606 | pass 1.0155/0.7762 | pass 0.7886/1.0155 |
| `Comparison.Int.Dense.native128` | pass 1.0067/0.9846 | inconclusive 1.3455/1.0353 | pass 0.9843/1.0196 | pass 1.0272/0.9832 |
| `runCheckRankDeficientMinusOne` | incomplete | regression 1.2821/1.2671@128 | incomplete | incomplete |
| `Certify.lowRank2At64` | invalid | regression 1.2610/1.3243@192 | invalid | incomplete |
| `runRowReduceLowRank2At64` | invalid | regression 1.5824/1.6123@24 | incomplete | incomplete |
| `Certify.dense` | incomplete | regression 1.1330/1.1264@256 | incomplete | regression 1.1016/1.1795@96 |

four-block toolchain split

| registration | x2→y1 | y1→y2 | y3→y4 | y4→candidate |
|---|---|---|---|---|
| `Comparison.Int.DeficientMinusOne.native96` | pass 0.9817/0.9912/0.9934/1.0105 | inconclusive 1.3179/1.2791/0.9826/0.9637 | pass 0.7676/1.0013/1.3911/0.7767 | pass 0.7591/1.0091/1.0148/1.3289 |
| `Comparison.Int.DeficientMinusOne.native128` | pass 0.9997/1.0153/1.0121/1.0121 | regression 1.2468/1.0202/1.2403/1.3049 | pass 1.2109/1.0123/1.0184/0.9911 | pass 0.7857/0.7776/1.2661/0.7823 |
| `Comparison.Int.DeficientHalfShifted.native256` | pass 1.0116/0.9874/0.9834/0.9821 | regression 1.2840/1.2725/1.0062/1.2803 | inconclusive 1.0075/1.2666/0.9953/1.2980 | pass 0.9914/1.0199/0.9983/0.9797 |
| `Comparison.Int.Dense.native128` | pass 1.0111/0.9660/0.9940/0.9969 | regression 1.3369/0.9924/1.3546/1.3542 | pass 0.7273/0.7457/1.3482/1.3244 | pass 1.3158/1.0507/0.9780/0.7634 |
| `runCheckRankDeficientMinusOne` | incomplete | regression 1.3183/1.0178/1.6214/1.2893@128 | incomplete | incomplete |
| `Certify.lowRank2At64` | invalid | invalid | invalid | invalid |
| `runRowReduceLowRank2At64` | invalid | incomplete | incomplete | incomplete |
| `Certify.dense` | incomplete | regression 1.1266/1.0052/1.2340/1.2370@128 | incomplete | pass 1.1191/0.8895/1.0061/1.0872@96 |

Regression verdicts by span, out of 8 registrations:

| span | two blocks | four blocks |
|---|---|---|
| x2→y1 | 0 (4 pass, 2 incomplete, 2 invalid) | 0 (4 pass, 2 incomplete, 2 invalid) |
| y1→y2 (#11170, Lean v4.36.0) | 7, plus 1 inconclusive | 5, plus 1 inconclusive, 1 invalid, 1 incomplete |
| y3→y4 (#11104, Lean v4.37.0-rc2) | 0 (1 inconclusive) | 0 (1 inconclusive) |
| y4→candidate | 1 | 0 |

Every regression verdict in both splits falls in y1→y2, except one two-block
`Certify.dense` regression in y4→candidate. Four two-block regressions were not
reproduced in four blocks. Each is kept above as measured.
- `Comparison.Int.DeficientMinusOne.native96`, y1→y2: two-block regression
  1.3295/1.2956; four-block inconclusive, 1.3179/1.2791/0.9826/0.9637.
- `Certify.lowRank2At64`, y1→y2: two-block regression 1.2610/1.3243@192;
  four-block invalid.
- `runRowReduceLowRank2At64`, y1→y2: two-block regression; four-block
  incomplete.
- `Certify.dense`, y4→candidate: two-block regression 1.1016/1.1795@96;
  four-block pass, 1.1191/0.8895/1.0061/1.0872@96.

All three y1→y2 cases regress at L2 below, where the signal floor is 1.0. In
y3→y4 and y4→candidate both arms come after v4.36.0, and `native96`, the
one registration whose layout dependence is measured, falls in two timing
bands under ASLR there (below). The 39 toolchain dispositions rest on the
L1/L2 rule, not on that measurement. In those two spans, single ratios
range from 0.73 to 1.39 in the displayed cells. Over every compared parameter,
including those of incomplete registrations, they range from 0.5603 to 1.5354
in four blocks and from 0.4902 to 1.5845 in two.

Cells marked invalid or incomplete come from the default signal floor (see
the schedule above). The layout collections below measure those registrations
with the floor multiplier at 1.0.

### Lean v4.36.0: a layout-dependent slow mode

The layout measurements sample one registration,
`Comparison.Int.DeficientMinusOne.native96`. From y2 on, its per-call time falls in
two bands, a fast one and a slow one, and with ASLR off a given executable
stays in one band; up to y1 only the fast band is seen. These measurements are evidence of layout
dependence for `native96`. For the 39 registrations as a group, the evidence is the L1/L2
pattern under Coverage below; a common mechanism across all 39 is not
measured. On one leased CPU, each value
is the median per-call time (ms) of one three-repeat run
([scripts/aslr2.sh](scripts/aslr2.sh)):

| arm | ASLR off (`setarch -R`) | ASLR on |
|---|---|---|
| base | 198, 198, 198 | 200, 202, 198, 201, 203, 199 |
| x2 | 202, 204, 202 | 201, 200, 202, 203, 201, 203 |
| y1 | 200, 200, 202 | 200, 201, 199, 201, 197, 197 |
| y2 | 268, 270, 271 | 268, 271, 202, 270, 198, 260 |
| y4 | 273, 271, 271 | 198, 199, 272, 205, 201, 267 |
| candidate | 270, 271, 272 | 268, 201, 198, 268, 267, 199 |

A sweep alternating y1 and y2 ([scripts/aslr.sh](scripts/aslr.sh)) made ten
runs per arm with ASLR off and ten with it on, 40 runs in all. With ASLR off,
y1 reads 198–202 ms and y2 266–271 ms. With
ASLR on, y2 is bimodal: 199–206 ms or 262–271 ms
(`layout-y1-y2.txt` in the raw layout archive below).
`perf stat` ([scripts/pstat.sh](scripts/pstat.sh)) ran 16 alternating y1/y2
pairs, 32 one-repeat runs in all. lean-bench auto-tunes the inner repeat
count, so the `native96` runs fall into three instruction-count groups. Within
each group, the two arms' instruction counts differ by at most 0.04%. The table
gives the group at about 42,110M instructions; the instruction and cycle
columns are per-arm medians within that group.

| arm | runs | ms per call | instructions | cycles |
|---|---|---|---|---|
| y1 | 6 | 200–208 | 42,114M | 10,911M |
| y2 | 7 | 200–202 (3 runs), 268–274 (4 runs) | 42,107M | 12,164M |

The other groups are at about 47,760M instructions
(y1 7 runs, y2 5), where y2 again splits (196–203 or 270–272 ms), and about
53,400M (y1 3 runs, y2 4), where both arms were fast (197–200 ms)
(`perf/stat.tsv` in the raw layout archive). `perf record` profiles of `native96` and `runRowReduceLowRank2At64`
(scripts/prof.sh) are led at both arms by the same allocator and GMP symbols:
`_int_free`, `mpn_mul_basecase`, `malloc`, `free`, `realloc` and
`mpz_init_set`
(`perf/*.txt` in the raw layout archive).

**Reproduction.** Prerequisites: Linux on x86-64, `setarch` (util-linux),
`taskset`, `perf`, and one otherwise unused CPU (`CPU` below).

1. Check out `7989f38a69` (y1) and `ae6f5a5553` (y2) in two directories, and
   run `lake build hexrank_bench` in each. Each checkout uses its own
   `lean-toolchain` and `lake-manifest.json`.
2. In each checkout, with ASLR off:

   ```
   setarch -R taskset -c CPU .lake/build/bin/hexrank_bench run \
     Hex.RankBench.Comparison.Int.DeficientMinusOne.native96 --repeats 3
   ```

   The reported median per-call time is about 200 ms at y1 and about 268 ms at
   y2.
3. For counters, run the benchmark with ASLR on (no `setarch -R`), as the
   recorded driver [scripts/pstat.sh](scripts/pstat.sh) did:
   `perf stat -x, -e instructions:u,cycles:u -- taskset -c CPU
   .lake/build/bin/hexrank_bench run <name> --repeats 1`, alternating the
   arms. Keep each run's stdout. lean-bench auto-tunes an inner count, and
   the stdout marks a repeat with inner count above 1 as `×2^k`. Compare only
   runs with the same inner count. The recorded driver kept only the elapsed
   time, so its runs are grouped by instruction count instead. In the group
   of the table above, instructions are 42,114M at y1 against 42,107M at y2,
   and cycles 10.9G against 12.2G.

The committed L2 exports confirm the split with ASLR off. `native96` reads
201.068 and 203.456 ms at y1, against 270.482 and 272.231 ms at y2
([attribution/layout/L2-y1-y2/](attribution/layout/L2-y1-y2/)).

The drivers used here are [scripts/aslr.sh](scripts/aslr.sh),
[scripts/aslr2.sh](scripts/aslr2.sh), [scripts/pstat.sh](scripts/pstat.sh)
and [scripts/prof.sh](scripts/prof.sh). They assume this host's layout, which
must be edited to reuse them:
- frozen executables in `/work/w22g-frozen/rank-<arm>`;
- one checkout per arm in `/work/w22g-rk-<arm>` (base and candidate in
  `/work/w22g-rbase` and `/work/w22g-rcand`);
- the leased CPU list in `$HEXR_CPUS`.

### Coverage of the 59

The layout collections ([attribution/layout/](attribution/layout/),
[scripts/rank-layout.sh](scripts/rank-layout.sh)) run all 59 with ASLR off and
the floor multiplier at 1.0, in two blocks, over base→y1 (L1) and y1→y2 (L2).
A registration is covered by the toolchain disposition when it passes at L1
and regresses at L2. Every other registration counts as library-side
until it is shown not to be.

- L1: 57 pass, 2 invalid. L2: 39 regression, 18 pass, 2 invalid.
- The 39 that pass at L1 and regress at L2 are covered.
- The 23 of the fixed-floor selection were measured base→candidate with
  ASLR on and the floor at 1.0 ([fixed-floor/](fixed-floor/)). 16 pass. 4
  regress and are among the 39 covered: `Certify.deficientHalfShifted` 1.23,
  `Certify.deficientMinusOne` 1.22, `Second.lowRank8At64` 1.24 and
  `runRankCertDense` 1.14. `Quotient.produceDeficient` regresses at
  1.1030@1024 (1.1037/1.1023). The 2 Rat native256 comparisons are invalid
  (below).
- `Quotient.prepareDeficient` and `Quotient.produceDeficient` pass at L1 and
  L2. In the campaign, `prepareDeficient` regresses at 256 (1.2119/1.1006) and
  384 (1.1992/1.1012), and is inconclusive at 128, 192, 512, 768 and 1024. As
  a follow-up, both were collected in four blocks over base→candidate and over
  every adjacent arm pair
  ([attribution/open-four-block/](attribution/open-four-block/),
  [scripts/rank-open.sh](scripts/rank-open.sh)).

| span | `prepareDeficient` worst | `produceDeficient` worst |
|---|---|---|
| base→candidate | pass 1.0899@384 (1.0942/1.0874/1.0924/1.0849) | pass 1.0901@768 (1.0768/1.0833/1.1017/1.0968) |
| base→x1 | pass 0.9902@256 | pass 0.9934@128 |
| x1→x2 | pass 1.0257@512 | pass 1.0177@256 |
| x2→y1 | pass 0.9934@128 | pass 0.9994@128 |
| y1→y2 | pass 0.9982@128 | pass 1.0030@128 |
| y3→y4 | pass 1.0892@768 (1.0841/1.1020/1.0944/1.0670) | pass 1.0815@512 (1.0835/1.0795/1.0855/1.0148) |
| y4→candidate | pass 1.0212@512 | pass 1.0153@512 |

Both pass in four blocks. The campaign's two-block `prepareDeficient`
regression and the two-block fixed-floor 1.1030@1024 for `produceDeficient`
were not reproduced in four blocks. A steady 1.08–1.09 at the larger sizes
remains, below the threshold. Its largest share is in y3→y4, the single
commit `e7109d516f` (#11104). That commit bumps Lean from v4.36.0 to
v4.37.0-rc2. It also replaces HexArith's local `Nat.extendedGcd` FFI with
core's, and adjusts other libraries. Of the adjacent spans, this one has
the largest measured slowdown (at parameter 768, `produceDeficient` reads
1.0740 over this span and 1.0901 end to end); the spans do not separate the toolchain from those source
changes.
Every other span is at most 1.0257. The drift is recorded as passing, and
`e7109d516f` is named so that it can be checked again when the toolchain or
HexArith next moves.

### Two comparisons not measured

`Comparison.Rat.Dense.native256` and `Comparison.Rat.DeficientMinusOne.native256`
are killed at their 120 s per-call cap in every repeat of every arm measured
here (base, y1, y2 and candidate). In
[hex-rank-10352](../hex-rank-10352/), `Dense` was measured in 2 of 6 blocks
(42.9 s and 47.3 s) and `DeficientMinusOne` in none. With the cap raised to
1800 s and one repeat, in two blocks ([raised-cap/](raised-cap/),
[scripts/rank-cap.sh](scripts/rank-cap.sh)):
- `Dense` takes 57.1/57.4 s at base and 57.0/60.2 s at candidate (1.00, 1.05,
  pass).
- `DeficientMinusOne` takes 68.3/68.0 s at base and 70.9/70.7 s at candidate
  (1.04, 1.04, pass).

Their record entry is: not measured at the configured 120 s cap in any arm
(#11734). The raised-cap base→candidate pair passes.

### Disposition per registration

The columns are the campaign, the rerun, L1 (base→y1, ASLR off), L2 (y1→y2,
ASLR off) and the fixed-floor base→candidate run. Each shows the verdict and,
for a regression or inconclusive, the largest median ratio among the parameters
with that verdict (four-decimal values from `analysis.json`).

| registration | campaign | rerun | base→y1 | y1→y2 | base→candidate, floor 1.0 | disposition |
|---|---|---|---|---|---|---|
| `Comparison.Rat.DeficientMinusOne.native256` | invalid | — | invalid | invalid | invalid | not measured at the configured cap (#11734) |
| `Comparison.Rat.Dense.native256` | invalid | — | invalid | invalid | invalid | not measured at the configured cap (#11734) |
| `Quotient.prepareDeficient` | regression 1.1562@256 | — | pass | pass | — | pass (4-block base→candidate) |
| `Quotient.produceDeficient` | incomplete | — | pass | pass | regression 1.1030@1024 | pass (4-block base→candidate) |
| `Quotient.blockFull` | incomplete | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `Quotient.checkDeficient` | incomplete | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `Second.lowRank2At1024` | invalid | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `Second.lowRank8At1024` | invalid | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `Witness.deficientHalf` | incomplete | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `Witness.deficientHalfShifted` | incomplete | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `Witness.deficientMinusOne` | incomplete | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `Witness.dense` | incomplete | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `Witness.lowRank2At64` | invalid | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `Witness.lowRank8At1024` | incomplete | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `runRankCertDeficientMinusOne` | incomplete | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `runRankCertLowRank2At1024` | incomplete | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `runRankCertLowRank2At64` | inconclusive 1.1050@16 | incomplete | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `runRankCertLowRank8At1024` | incomplete | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `runRowReduceLowRank2At1024` | incomplete | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `runRowReduceLowRank8At1024` | incomplete | — | pass | pass | pass | pass (base→candidate at signal floor 1.0) |
| `Certify.deficientHalf` | regression 1.2875@32 | — | pass | regression 1.5351@16 | — | toolchain: Lean v4.36.0 |
| `Certify.deficientHalfShifted` | incomplete | — | pass | regression 1.4304@16 | regression 1.2321@128 | toolchain: Lean v4.36.0 |
| `Certify.deficientMinusOne` | incomplete | — | pass | regression 1.3965@16 | regression 1.2232@32 | toolchain: Lean v4.36.0 |
| `Certify.dense` | regression 1.7979@16 | — | pass | regression 1.4916@16 | — | toolchain: Lean v4.36.0 |
| `Certify.lowRank2At64` | regression 1.3266@24 | — | pass | regression 1.3286@16 | — | toolchain: Lean v4.36.0 |
| `Certify.lowRank8At64` | regression 1.2336@32 | — | pass | regression 1.2634@16 | — | toolchain: Lean v4.36.0 |
| `Comparison.Int.DeficientHalf.native128` | inconclusive 1.1674 | inconclusive 1.7496 | pass | regression 1.3389 | — | toolchain: Lean v4.36.0 |
| `Comparison.Int.DeficientHalf.native192` | inconclusive 1.1012 | pass | pass | regression 1.3138 | — | toolchain: Lean v4.36.0 |
| `Comparison.Int.DeficientHalf.native256` | regression 1.2179 | — | pass | regression 1.2133 | — | toolchain: Lean v4.36.0 |
| `Comparison.Int.DeficientHalfShifted.native128` | regression 1.3167 | — | pass | regression 1.3698 | — | toolchain: Lean v4.36.0 |
| `Comparison.Int.DeficientHalfShifted.native192` | inconclusive 1.1500 | inconclusive 1.1534 | pass | regression 1.3640 | — | toolchain: Lean v4.36.0 |
| `Comparison.Int.DeficientHalfShifted.native256` | regression 1.2734 | — | pass | regression 1.2743 | — | toolchain: Lean v4.36.0 |
| `Comparison.Int.DeficientMinusOne.native128` | regression 1.2847 | — | pass | regression 1.2536 | — | toolchain: Lean v4.36.0 |
| `Comparison.Int.DeficientMinusOne.native192` | regression 1.1964 | — | pass | regression 1.2138 | — | toolchain: Lean v4.36.0 |
| `Comparison.Int.DeficientMinusOne.native96` | regression 1.3287 | — | pass | regression 1.3416 | — | toolchain: Lean v4.36.0 |
| `Comparison.Int.Dense.native128` | inconclusive 1.1385 | regression 1.3911 | pass | regression 1.3235 | — | toolchain: Lean v4.36.0 |
| `Comparison.Int.Dense.native96` | inconclusive 1.1047 | inconclusive 1.1968 | pass | regression 1.3296 | — | toolchain: Lean v4.36.0 |
| `Comparison.Int.LowRank8At64.native256` | inconclusive 1.1136 | inconclusive 1.0823 | pass | regression 1.1902 | — | toolchain: Lean v4.36.0 |
| `Second.deficientHalf` | regression 1.3842@32 | — | pass | regression 1.4619@16 | — | toolchain: Lean v4.36.0 |
| `Second.deficientHalfShifted` | regression 1.3554@32 | — | pass | regression 1.4439@24 | — | toolchain: Lean v4.36.0 |
| `Second.deficientMinusOne` | regression 1.3133@48 | — | pass | regression 1.3906@16 | — | toolchain: Lean v4.36.0 |
| `Second.dense` | regression 1.4018@32 | — | pass | regression 1.4437@16 | — | toolchain: Lean v4.36.0 |
| `Second.lowRank2At64` | regression 1.1632@16 | — | pass | regression 1.1948@96 | — | toolchain: Lean v4.36.0 |
| `Second.lowRank8At64` | invalid | — | pass | regression 1.2624@96 | regression 1.2442@64 | toolchain: Lean v4.36.0 |
| `runCheckRankDeficientHalf` | regression 1.7104@16 | — | pass | regression 1.7887@32 | — | toolchain: Lean v4.36.0 |
| `runCheckRankDeficientHalfShifted` | regression 1.7264@32 | — | pass | regression 1.7401@32 | — | toolchain: Lean v4.36.0 |
| `runCheckRankDeficientMinusOne` | regression 1.4460@24 | — | pass | regression 1.7744@16 | — | toolchain: Lean v4.36.0 |
| `runCheckRankDense` | regression 1.4409@64 | — | pass | regression 1.7891@32 | — | toolchain: Lean v4.36.0 |
| `runCheckRankLowRank2At64` | regression 1.5501@24 | — | pass | regression 1.5437@32 | — | toolchain: Lean v4.36.0 |
| `runCheckRankLowRank8At64` | regression 1.5809@32 | — | pass | regression 1.6253@16 | — | toolchain: Lean v4.36.0 |
| `runRankCertDeficientHalf` | regression 1.1533@16 | — | pass | regression 1.2090@16 | — | toolchain: Lean v4.36.0 |
| `runRankCertDeficientHalfShifted` | regression 1.1691@32 | — | pass | regression 1.1393@16 | — | toolchain: Lean v4.36.0 |
| `runRankCertDense` | incomplete | — | pass | regression 1.1383@16 | regression 1.1355@16 | toolchain: Lean v4.36.0 |
| `runRowReduceDeficientHalf` | regression 1.2056@192 | — | pass | regression 1.7865@16 | — | toolchain: Lean v4.36.0 |
| `runRowReduceDeficientHalfShifted` | regression 1.5266@32 | — | pass | regression 1.7576@24 | — | toolchain: Lean v4.36.0 |
| `runRowReduceDeficientMinusOne` | regression 1.1992@256 | — | pass | regression 1.7282@16 | — | toolchain: Lean v4.36.0 |
| `runRowReduceDense` | regression 1.3742@64 | — | pass | regression 1.7686@16 | — | toolchain: Lean v4.36.0 |
| `runRowReduceLowRank2At64` | regression 1.5657@32 | — | pass | regression 1.5959@24 | — | toolchain: Lean v4.36.0 |
| `runRowReduceLowRank8At64` | regression 1.2082@16 | — | pass | regression 1.3565@16 | — | toolchain: Lean v4.36.0 |

## Disposition

- **Toolchain, Lean v4.36.0** (39 registrations). The project coordinator accepted
  this disposition on 2026-12-17 (coordinator ruling, not recorded elsewhere
  in the repository): a slowdown introduced by the Lean v4.36.0 toolchain,
  outside the library. The evidence is: every one of the 39 passes
  at L1 and regresses at L2. For the sampled registration `native96`, the
  timing falls in two layout-dependent bands from y2 on, and its instruction
  count is the same at y1 and y2 to within 0.04%.
  The profiles of `native96` and `runRowReduceLowRank2At64` are led by
  allocator and GMP symbols at both arms. The counters and profiles cover those
  two registrations only. The evidence and the reproduction recipe are above. #11170
  (y1→y2) changes no file under `HexRank/` or `bench/HexRank/` and keeps the
  `lean-bench` pin. It bumps the toolchain and updates 13 package pins
  (keeping `lean-bench`, `NautyFFI` and `MD4Lean`), with build-configuration
  changes and small source adjustments in HexGroebner, HexOrderedFn, HexRealClosure, HexReflect,
  HexSparsePoly and HexGraphIso.
- **Pass**: 16 at base→candidate with the floor multiplier at 1.0, and
  `Quotient.prepareDeficient` and `Quotient.produceDeficient` at base→candidate
  in four blocks. Their 1.08–1.09 is passing drift. Its largest measured
  share is over y3→y4 (`e7109d516f`, #11104: Lean v4.37.0-rc2 plus the source
  changes listed above), and every other span is at most 1.0257.
- **Not measured** at the configured 120 s cap in any arm (#11734): the two
  Rat native256 comparisons. Their raised-cap base→candidate pair passes.

Every campaign registration without a pass has a disposition, and none is
attributed to HexRank source. One attribution-split result has no identified
cause: the two-block `Certify.dense` regression in y4→candidate
(1.1016/1.1795@96), which passes there in four blocks.

## Head check

The comparison above ends at the candidate `9486e4a75`, built with Lean
v4.37.0-rc2. The Phase 6 head is on Lean v4.37.0 with updated package pins,
so the candidate was compared with the head executable on the same schedule
and verdict rule ([head-check/](head-check/)). The arms are `head-check-candidate`
and `head-check-head` in [binaries.json](binaries.json). Both were rebuilt on
the measurement host and are statically linked to the Lean runtime
([head-check/ldd.txt](head-check/ldd.txt)). The head executable reports a
dirty tree because an untracked audit module was present; no tracked file
differed.

The 68 registrations ran in four two-block shards, one CPU each (140, 177,
148, 179); the one-minute host load at the start of each run (`runs.json`)
was 44–114 ([head-check/campaign/merged.json](head-check/campaign/merged.json)): 62 pass,
2 regressions, 2 inconclusive, 2 incomplete. The polynomial-carrier
registrations (`RatPoly`, `Mv`) all pass; the median of their 60 rung medians
is 0.963. The 64 `Certify` rungs have median 1.002. The non-pass set is
`Certify.deficientHalfShifted` (regression, 1.2551/1.2527 at 128),
`Certify.lowRank8At64` (regression, 1.1878/1.2009 at 128),
`Certify.deficientMinusOne` and `Certify.deficientHalf` (inconclusive), and
`Certify.dense` and `Certify.lowRank2At64` (incomplete).

These six were split in four blocks at `b15d55216` (`head-check-deps`: every
dependency change and the HexRank changes before the toolchain bump, still on
Lean v4.37.0-rc2) and `d67fba118` (`head-check-lean`: the Lean v4.37.0 bump),
one CPU per pair, with a one-minute load of 58–152 at the start of each run
([head-check/attribution/](head-check/attribution/)). The HexRank changes in
the first step are docstrings and the removal of the unused `nthInt` from
`HexRank/Kernel.lean`; from `d67fba118` to the head HexRank gains one
docstring. Rung medians at the head and in the two steps, for every rung
with a head median above 1.10 and every rung a step flags (– where a step has
no eligible pair at that rung):

| registration | rung | head | candidate → `b15d55216` | `b15d55216` → `d67fba118` |
|---|---|---|---|---|
| deficientHalfShifted | 128 | 1.254 regression | 1.265 regression | 0.960 pass |
| deficientHalfShifted | 64 | 1.127 regression | – | 1.011 pass |
| deficientHalfShifted | 256 | 1.114 inconclusive | 0.997 pass | 0.954 pass |
| lowRank8At64 | 128 | 1.194 regression | 1.105 inconclusive | – |
| lowRank8At64 | 256 | 1.135 inconclusive | 1.130 regression | 0.916 pass (rerun) |
| lowRank8At64 | 32 | 1.184 regression | – | – |
| deficientMinusOne | 32 | 1.143 inconclusive | 0.983 pass | – |
| deficientMinusOne | 48 | 0.885 pass | 1.192 regression | – |
| deficientMinusOne | 128 | 1.104 inconclusive | 0.864 pass | 1.060 pass |
| deficientHalf | 256 | 1.105 inconclusive | 1.026 pass | 0.982 pass |
| deficientHalf | 128 | 1.013 pass | 1.109 inconclusive | 1.124 regression |
| dense | 64 | 1.216 inconclusive | – | – |
| dense | 96 | 1.122 inconclusive | 0.991 pass | 0.916 pass |
| lowRank2At64 | 192 | 1.152 inconclusive | – | 1.001 pass (rerun) |

The `deficientHalfShifted` regression at 128 reproduces in the dependency
step (1.265, regression) and not in the toolchain step (0.960). For
`lowRank8At64` the dependency step is inconclusive at 128 (1.105) and
regresses at 256 (1.130), where the toolchain step passes (0.916, rerun); the
toolchain step has no eligible pair at 128, and the dependency step passes at
64 (1.014), where the head pair has none. The other
flags do not reproduce at the same rung in either step, and two step results
(`deficientMinusOne` at 48, 1.192, and `deficientHalf` at 128, 1.124) flag
rungs that pass at the head. At this load many rungs fell below the signal
floor and have no eligible pair: the first `b15d55216` → `d67fba118` pairs of
`lowRank2At64` and `lowRank8At64` were invalid for that reason (no eligible
row), and their unchanged reruns left one rung each. No flag lands on a HexRank
code change: the HexRank changes over the span are documentation and the
removal of a definition no executable used.

For the two head regressions, every eligible rung of the head pair (median,
then the AB and BA ratios) and of the first step (four-block median, then the
four ratios):

`Certify.deficientHalfShifted`:

| rung | head | candidate → `b15d55216` |
|---|---|---|
| 24 | 0.911 (0.83, 0.99) | 0.734 (0.74, 0.73, 0.71, 1.01) |
| 32 | 0.992 (1.03, 0.95) | – |
| 64 | 1.127 (1.12, 1.14) | – |
| 128 | 1.254 (1.26, 1.25) | 1.265 (0.97, 1.28, 1.25, 1.28) |
| 192 | 0.964 (0.93, 1.00) | 1.000 (0.96, 1.04, 0.92, 1.19) |
| 256 | 1.114 (1.09, 1.13) | 0.997 (0.91, 0.91, 1.13, 1.08) |

`Certify.lowRank8At64`:

| rung | head | candidate → `b15d55216` |
|---|---|---|
| 16 | 0.939 (0.87, 1.01) | – |
| 24 | 0.988 (0.99, 0.98) | 0.980 (0.99, 0.97, 0.95, 0.99) |
| 32 | 1.184 (1.12, 1.25) | – |
| 48 | 1.050 (1.10, 1.00) | – |
| 64 | – | 1.014 (0.97, 1.25, 1.03, 1.00) |
| 96 | 0.993 (0.89, 1.09) | 1.085 (0.97, 1.18, 1.21, 0.99) |
| 128 | 1.194 (1.19, 1.20) | 1.105 (1.13, 1.08, 1.14, 1.05) |
| 192 | 1.000 (1.00, 1.00) | 1.003 (1.00, 0.99, 1.01, 1.01) |
| 256 | 1.135 (1.09, 1.18) | 1.130 (1.15, 1.11, 1.22, 0.97) |

The excess is at the power-of-two sizes (32, 64, 128, 256) and is worst at
128 in both registrations; the neighbouring sizes 24, 96 and 192 read
0.91–1.00, and 256 is no worse than 128, so the excess does not grow with
size. It is attributed to the first step, whose executable changes are in the
dependencies (`HexPoly/Dense.lean`, `HexPoly/Tick.lean`, `HexBasic/Sort.lean`
and small changes in `HexPoly/Euclid/Content.lean`, `HexPoly/Interpret.lean`
and `HexPoly/Operations.lean`); the first step reproduces it clearly only at 128, and has no
eligible pair at 32 or 64 at this load. It was not profiled, so the mechanism
is not established. The coordinator accepted it as a constant factor
attributed to the dependency step, not a HexRank change (coordinator ruling,
2026-12-18 00:27Z); the dependency step is followed up in #11843.

## Data

| path | collection | blocks |
|---|---|---|
| [campaign/](campaign/) | base→candidate, 266 registrations | 2 |
| [rerun/](rerun/) | the 7 inconclusive, rerun once | 2 |
| [stopped-four-block/](stopped-four-block/) | the earlier campaign attempt, stopped for cost (completed runs only) | 4 |
| [attribution/two-block/](attribution/two-block/) | 8 names: base→x1, x1→x2, x2→candidate | 2 |
| [attribution/two-block-toolchain/](attribution/two-block-toolchain/) | 8 names: x2→y1, y1→y2, y3→y4, y4→candidate | 2 |
| [attribution/four-block-toolchain/](attribution/four-block-toolchain/) | 8 names, the same four spans | 4 |
| [attribution/layout/](attribution/layout/) | 59 names, base→y1 (L1) and y1→y2 (L2), ASLR off, floor 1.0 | 2 |
| [fixed-floor/](fixed-floor/) | 23 names, base→candidate, floor 1.0 | 2 |
| [attribution/open-four-block/](attribution/open-four-block/) | 2 names, base→candidate and every adjacent span, floor 1.0 | 4 |
| [raised-cap/](raised-cap/) | 2 Rat native256 names, base→candidate, cap 1800 s, 1 repeat | 2 |
| [head-check/campaign/](head-check/campaign/) | 68 names, candidate→head | 2 |
| [head-check/attribution/](head-check/attribution/) | 6 names, candidate→`b15d55216` and `b15d55216`→`d67fba118`, with the rerun of two | 4 |

The ASLR sweeps (`layout-y1-y2.txt`, `layout-all-arms.txt`), the `perf stat`
counters (`perf/stat.tsv`), the benchmark stdout of the profiled runs
(`perf/*.run`) and the `perf report` symbol and object tables (`perf/*.txt`;
the `perf record` data was not kept) behind the layout tables are in
`rank-layout-raw.tar.gz`, SHA-256
`315cd77a36fe4ef26b2eb56b24db96d04b78004dffff16fe0993174d61a11956`. The SHA-256
of each member is listed in
[attribution/layout/raw-archive.sha256](attribution/layout/raw-archive.sha256).
SPEC/benchmarking.md places raw archives in the `bench-data` release, listed
in `reports/bench-results/raw/MANIFEST.tsv`. This one is not there: it is
retained locally and has not been uploaded to bench-data. Its upload is left
to the maintainer, so the manifest entry is outstanding. Its contents carry
the neutral host label. The tables above that come from it (the ASLR sweeps,
the `perf stat` groups and the leading profile symbols) can be checked only
against that archive. The committed L2 exports confirm the y1/y2 split
independently.

To re-collect, use `scripts/bench/phase6_compare.py` as merged in #11688
(`0d6ebcd97`). Its two-block schedule and verdict rule are the ones the
campaign used, and it adds `--blocks 4` and `--extra`. Build the arms at the
commits in `binaries.json` and check their SHA-256 values. `collect` refuses a
CPU that is not in `$HEXR_CPUS`, and requires a fresh `--out` directory. Each
shard's names, orders and extra run arguments are in its `selection.json`,
and each shard ran on one CPU, recorded as `cpu` in its `runs.json`. The
campaign and the rerun, from the repository root, with `BASE`/`CAND` the
absolute paths of the base and candidate executables, `BASE_CWD`/`CAND_CWD`
their checkouts, and `new/` a fresh output directory:

```
R=reports/bench-results/hex-rank-phase6-comparison
P=scripts/bench/phase6_compare.py
mkdir -p new/names
collect_set() {  # $1 = campaign or rerun: run its shards in parallel, then analyze
  for d in $R/$1/*/; do
    [ -f $d/selection.json ] || continue
    s=$(basename $d)
    cpu=$(jq -r '.[0].cpu' $d/runs.json)
    jq -r '.names[]' $d/selection.json > new/names/$1-$s.txt
    HEXR_CPUS=$cpu python3 $P collect --blocks 2 --cpu $cpu \
      --baseline $BASE --candidate $CAND \
      --baseline-cwd $BASE_CWD --candidate-cwd $CAND_CWD \
      --out new/$1/$s --names-file new/names/$1-$s.txt &
  done
  wait
  for d in new/$1/*/; do python3 $P analyze --out $d; done
}
collect_set campaign
python3 $P merge --names-file $R/names.txt \
  --output new/campaign/rank-merged.json new/campaign/rank-*/
# check the campaign verdicts before starting the rerun
collect_set rerun
python3 $P merge --names-file $R/rerun/names.txt \
  --output new/rerun/merged.json new/rerun/r-*/
```

The campaign runs to completion first, and the rerun follows it, as in the
record. The committed rerun selections are the campaign's seven
inconclusive registrations.

On another host, substitute CPUs from its own lease for the recorded ones.
For an attribution collection, use the arms of its span and the `--blocks`
shown by its `orders`. Append `--extra` followed by its `extra_run_args`,
which is empty for the two-block and four-block toolchain splits. For the L1
and L2 layout collections, `--baseline` and `--candidate` are wrappers that
run the executable under `setarch -R`
([scripts/rank-layout.sh](scripts/rank-layout.sh) writes them). The drivers in
[scripts/](scripts/) are the ones that produced these directories. Their
inputs are fixed paths, which must be edited to reuse them:
- frozen executables `/work/w22g-frozen/rank-<arm>`, with `<arm>` one of
  `base`, `x1`, `x2`, `y1`, `y2`, `y3`, `y4` and `cand`;
- one checkout per arm, `/work/w22g-rk-<arm>`, except base and candidate in
  `/work/w22g-rbase` and `/work/w22g-rcand`;
- a separate checkout holding the collector, `/work/w22g-rabench`, for
  `rank-layout.sh`, `rank-open.sh` and `rank-cap.sh`; `bisect.sh` runs the
  collector of the current directory;
- an existing directory `/work/w22g-bench/prof` for `pstat.sh` and `prof.sh`
  (`prof.sh` creates it);
- `$HEXR_CPUS`, the leased CPU list. `bisect.sh`, `rank-layout.sh` and
  `rank-open.sh` expand ranges such as `97-104`; `rank-cap.sh` needs the CPUs
  listed individually, as `97,98`. `bisect.sh` needs one CPU per name in its
  list, `rank-open.sh` fourteen (seven spans, two names) and `rank-cap.sh`
  two; `rank-layout.sh` spreads its names over however many it is given. The
  other drivers pass `$HEXR_CPUS` to `taskset -c` and need a single CPU.

[scripts/rank-layout.sh](scripts/rank-layout.sh) runs from a directory
holding `rank-nonpass.txt` and `rank-unmeasured.txt`, which are
[attribution/nonpass.txt](attribution/nonpass.txt) and
[fixed-floor/names.txt](fixed-floor/names.txt). `rank-layout.sh`,
`rank-open.sh` and `rank-cap.sh` write to fixed `out-rank-*` directories,
which must not already exist; `bisect.sh` writes to its `OUT` argument,
`pstat.sh` and `prof.sh` to the profiling directory, and the ASLR scripts to
standard output.

Each collection directory holds the shard name files, and per shard
`selection.json`, `runs.json`, `analysis.json` and every export, stdout and
stderr, gzipped and scrubbed. The campaign, rerun, attribution, L1/L2 and
fixed-floor collections also have a merged summary; the open-name and
raised-cap collections have per-shard analyses only. The stopped four-block
collection holds the run records it completed. The collection scripts are in
[scripts/](scripts/); `bisect.sh` drives the attribution splits.
