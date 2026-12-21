# Real-closure Phase 4 evidence

## Compiled MetiTarski functional validation

The input is the degree-15 polynomial from section 4 of
[de Moura and Passmore, CADE 2013](https://www.cl.cam.ac.uk/~gp351/infinitesimals.pdf),
followed by `Y³ + x³ + 1` over its least real root `x`.
`bench/HexRealClosure/Phase4.lean` runs the actual native complete-root API
and the canonical real-algebraic backend on these same inputs.
It flushes every completed stage, checks root equations and multiplicities
after isolation, and reports construction of `x³ + 1` as a separate stage.
The independently verified interval `(-1875/2048, -1875/4096)` selects the
least root. The historical runs below precede these explicit stage and
selection checks.

[Retained outputs and metadata](bench-results/real-closure-phase4-functional/)
identify the exact source, executable hash, automatically leased CPU, host,
start and end times and operational timeout. Every completed or interrupted
arm is retained. These runs validate the workload; they are not a fixed
trial-major scientific comparison.

The native arm completed in 5.52 seconds on the shared host. Its first
isolation returned three roots and took 4.98 seconds; the second returned
one root and took 0.150 seconds. Both equation and multiplicity checks passed.
The canonical backend arm reached the 1800-second operational cap. Its stdout
was buffered and empty when the process was terminated, so the last completed
stage cannot be established from that output.
This timeout is a censored observation, not a completed timing sample or a
quantified speedup. No rerun of that tagged executable has been collected.
Its second-isolation window excluded construction of `x³ + 1`; that setup was untimed in the
historical run.

### Flushed and build-bound functional runs

The retained `flushed-native-d84e506` run checks the least-root interval and
reports coefficient construction separately. It completed in 5.47 seconds;
first isolation took 4.94 seconds, construction 0.00372 seconds and second
isolation 0.149 seconds. Its source is preserved by
`issue-10378-phase4-flushed-source`.

The `build-bound-native-91bcb67` and `build-bound-canonical-91bcb67` runs
also retain a successful build log and its hash. Both use the executable
SHA-256 `d5b10c63a1edaa05a05459415cea7b225834788276b9493d0a01f721795c9bad`
from source `91bcb67124367f70d24c607371eb017b80237560`, preserved by
`issue-10378-phase4-build-bound-source`. The native run completed in
7.08 seconds: first isolation 6.51 seconds, construction 0.00399 seconds,
second isolation 0.160 seconds. All root-selection, equation and multiplicity
checks passed.

The `snapshot-native-7b63305` run executes a retained copy of the hashed
binary, records Lean 4.35.0-rc3 and Lake 5.0.0-src, and completed all checks
in 5.47 seconds. Its source is preserved by
`issue-10378-phase4-snapshot-source`. The copied executable remains at
`~/.codex/tasks/hex-10378/phase4-snapshot-native/hexrealclosure_phase4`;
the committed archive retains its hash, build log, metadata and output.
The flushed, build-bound and snapshot native runs execute the same binary
`d5b10c63…`; their 5.47, 7.08 and 5.47-second observations record shared-host
variation on byte-identical code, rather than a source-change effect.

The canonical run completed first isolation in 40.26 seconds, returned
three roots and passed the least-root interval check. It then reached the
1800-second cap before the coefficient-construction stage completed;
metadata records signal 9 and exit code −9. This localizes the unfinished
work to construction of the second polynomial, rather than its isolation.
The canonical construction uses generic real-algebraic multiplication and
exactification: products of the degree-15 operands can form degree-225 product
eliminants before exact factorization. This is a plausible mechanism; the
canonical arm was not profiled. The native construction instead reduces
inside `ℚ(α)`. Consequently the retained canonical arm supplies no second
isolation measurement. The 91bcb67 build logs show Lake's target was up
to date at a clean source commit. The 7b63305 snapshot log records compilation
of the Phase4 driver and executable against cached dependencies. Neither
build recompiles the dependency graph from an empty cache.
These are retained functional observations from a shared host, including
changed apparatus and censored execution. They are not a scientific timing
comparison or a quantified speedup.

The unprofiled native run of the profiled binary spends about 90% of its
5.52-second process time in first isolation over `ℚ` (4.98 seconds). The
build-bound native run spends about 92% there. The preliminary whole-process
profile therefore mostly describes this base-field path. It provides little evidence
about the algebraic tower stage. The separately filtered first- and
second-stage attribution is retained in the
[MetiTarski root-operation profiles](bench-results/real-closure-metitarski-kernels/).

## Preliminary native profile

[Retained profile metadata and reports](bench-results/real-closure-phase4-native-profile/)
cover one compiled native MetiTarski run, at 99 Hz `cycles:u` with
8192-byte DWARF call stacks. The exact compiled source is
`b2cea573a742a279dc07e8626f64b570c19d0c2e`; the binary SHA-256 is
`3edbc3503a26592c2dc36410d5a30e81d571306aa4a835d997c90154578a62af`.
The source is preserved by the upstream tag
`issue-10378-phase4-profile-source`. The measured repository at
`2a20b4e3c0d6725a3bec38e88aa92ea625390a59`
adds only evidence files to that source; its driver and Lake configuration
match the compiled source. The current driver includes later stage checks. Both stages
and the equation/multiplicity checks completed.

The profile retained 539 samples and reported zero lost samples. The largest
exclusive symbols were GMP half-gcd (`__gmpn_hgcd2`, 14.68%), `div2`
(9.90%), `malloc` (8.82%), and GMP gcd (`__gmpn_gcd_11_x86_64`, 5.81%).
The retained leaf categorization assigns 53.72% to GMP arithmetic (including
`div2`) and 30.50% to allocation; 8.63% lies below the report's displayed
threshold. These exclusive samples show substantial exact rational arithmetic and
allocation cost. Stack unwinding did not recover reliable inclusive Hex
callers. This whole-process profile includes untimed checks and uses 99 Hz;
it does not satisfy the filtered 1 kHz LeanBench/Samply profile contract in
`SPEC/profiling.md`. They do not separate the two isolation stages or supply exact
operation counts. Sampling percentages describe this one shared-host run.

The 4,833,596-byte raw profile is retained at the local path and SHA-256
recorded in metadata (`2ecc4899ef1b3b7c7f2d0cf98c23a19d739a3be2d673d64d4aa9e1ff751da14d`).
The historical gather profile with missing exact source provenance is not
used for this attribution.

## Exact workload provenance

The retained independent checks use python-flint 0.9.0 to establish that
the MetiTarski degree-15 polynomial is irreducible and squarefree. An exact
rational Sturm sequence finds three real roots and verifies the least-root
interval, with no root below it. Reproduce these checks with
`python3 scripts/oracle/real_closure_phase4_inputs.py --paper PAPER.pdf`
in an environment with the pinned versions. The checker verifies the supplied PDF hash; the formulas
were manually transcribed and checked against section 4, PDF page 14.
`input-checks.json` records this checker's hash and is the current input
verification; `workload-checks.json` retains the earlier, narrower check.
Retain a new compiled functional run with
`python3 scripts/bench/real_closure_phase4.py native NEW_OUTPUT_DIRECTORY`
(or `canonical`); the runner requires a clean checkout, retains a successful
`lake build hexrealclosure_phase4` log, refuses to overwrite evidence and
copies the built executable into that directory, hashes and executes that
snapshot, and records Lean and Lake versions, CPU model, OS, kernel, source
commit, binary hash and termination signal. The output directory must be
outside the checkout; copy the metadata, logs and output into the report
archive afterwards. Lake validates its cached input hashes, including artifacts
restored from other worktrees; the retained build is not a fresh compilation.
Z3 4.15.4 checks the printed first `tower8` polynomial under `0 < ε < 1`.
The paper prints a constant term `4 − 2ε² + 4`, giving

`P(x) = (x² − εx − 2)² + 4 − 2ε²`.

It has no real root for `0 < ε < 1`; the exact Z3 check is unsatisfiable.
The paper PDF SHA-256 and formula are in the retained checks. The
[original CADE-24 example archive](bench-results/real-closure-cade24-inputs/README.md)
supplies the executed `tower8.py` input: its constant is `4 − 2ε²`, without
the extra `+4`. The third assignment also differs from its printed label:
the executed list is degree four. That archive records every script hash,
the five literal tower stages and exact source agreement of the clean/eager
arms except for their normalization setting. These source checks do not
supply the outstanding Hex execution, caller π/e procedures or counters.

## Short product-chain normalization comparison

The [retained matched clean/eager comparison](bench-results/real-closure-normalization-d73e2f/README.md)
checks four Rat-extension sizes, all 64 arithmetic prefixes and 48 timed arms
from a preregistered fixed schedule. Both storage policies use one prepared
root and the same native packing. The non-monic head disables production monic
reduction, so clean follows that unreduced production regime. Eager was faster in every paired trial for
this short family. The archive retains actual stored/query coefficient growth,
source and executable bindings, exact independent checks and all command outputs.

This family has one extension and 2n linear-seed products, eager denominators
at most 4, and direct Sturm queries; degree 2 takes the linear endpoint fast
path. These observations do not determine a normalization policy or satisfy
whole-tower normalization, scaling, operation-counter or time-budget coverage.

## Nested clean/eager measurements

The [nested matched comparison](bench-results/real-closure-nested-measurement-ca2e22/README.md)
retains all 96 adjacent AB/BA arms from six fixed trial-major trials, at depths
one and two and product counts 2, 4, 8 and 16. Every arm computes
`(1 + alpha_d)^m / (alpha_d - 3)` in the actual validated tower with heads
`(2X^2 - alpha_(d-1))(X - 3)`. All sixteen endpoints pass native checked
reading and root/query replay, and eight paired FLINT exact-value checks.

Each arm reduces or retains representations at every level and builds its
own lower-level evidence. The depth-two ratios and evidence sizes therefore
include those lower-level effects as well as top-level storage.
These nonmonic heads disable production monic reduction. Clean packing keeps
nonzero representatives unreduced; eager reduces against the full working
cubic, including its extraneous root 3. This comparison does not measure
production reduction under monic clean heads or a minimal quadratic policy.
Both arms exercise the nonconstant inversion gcd split; these data do not
isolate storage policy, a smaller defining polynomial after splitting and an
irreducibility fast path from one another.
The timer includes product/division, recursive arithmetic and packing's
selected-root queries, plus encoding and hashing the result. Context setup,
final query evidence, checked reading and replay occur outside timing.

At depth one with two products the paired direction is mixed. Eager is lower
in all six pairs of every other parameter combination. At depth two, the
paired eager/clean median falls from 0.134639 for two products to 0.039732 for
sixteen. The largest endpoint retains 765/221 stored bytes and
6,211,399/17,869 final-query bytes for clean/eager. Final evidence is produced
outside timing; these sizes do not measure its construction or replay cost.
The linked archive retains all medians, ranges, coefficient degrees and bits,
source/binary identities, raw points and host activity. These are finite
family observations and do not determine a global normalization policy.

The separate [generated-C diagnostics](bench-results/real-closure-nested-diagnostics-c7d917/README.md)
retain callback counts, polynomial gcd/xgcdLeft entries and Lean/GMP integer
gcd entries from source `c7d917` and an instrumented binary, rather than the
measured `ca2e22` executable. These counts do not attribute the timing ratios. For depth two and four products, both policies enter polynomial
gcd and xgcdLeft 23 times each, while clean/eager enter integer gcd
248,512/82,295 times. Callback categories also nest: division invokes
multiplication and inversion, and inversion invokes gcd/xgcd sites; do not
sum these categories. Lean and GMP count different layers of the same calls;
they must not be added. Counts exclude setup and final evidence production,
and omit the fast polynomial `*With` entries. The traced depth-three clean
preparation hit its 600-second cap before entering the counted workload.
That retained interruption supplies no clean depth-three expression timing
or matched depth-three comparison.

## Deep-tower measurements

These runs measure a five-stage adaptation of the archived `tower8` and three
nested-radical towers. They use the executables `hexrealclosure_tower`
(`bench/HexRealClosure/TowerMeasurements.lean`) and
`hexrealclosure_nested_normalization`
(`bench/HexRealClosure/NestedNormalization.lean`). The five-stage workload
keeps `tower8`'s five defining polynomials over one positive infinitesimal
`ε` and replaces π and e by 3 and 2. It selects the least real root at
every stage, whereas the archived script selects root index zero, which is a
different root at r0; the workload is therefore not an execution of
`tower8`. A censored point claims nothing beyond its cap.

**Storage arms.** *Clean* stores representatives unreduced. In the
five-stage tower, T1 and T2 it passes no cleanliness predicate; in T3 it
passes the parent's production predicate (see below). *Eager* differs by
family:

- In the five-stage tower, eager passes the production predicate, so
  production reduces a level only when its selected head is monic with
  coefficients that pass `isClean`.
- In T1 and T2 (below), eager passes the parent's production predicate and
  the bench packing reduces every stored value modulo the monic quadratic
  head.
- T3's head `(2X² − α)(X − 3)` is not monic, so production never reduces
  it. Both arms pass the parent's production predicate, and eager packing
  reduces every stored value modulo the monic associate of the full cubic.

**Protocol.** Each run is one single-threaded process pinned to one CPU,
with the host's load average recorded before it, and every completed run is
retained.

- *Five-stage runs.* Each arm runs alone, clean then eager. A driver samples
  the process with `eu-stack` every 5 s, reads peak resident memory as
  `VmHWM` from `/proc` at each sample, and kills the process 1800 s after
  launch. The cap covers the whole process, including the earlier stages.
  The baseline ran on one automatically leased CPU (163) for both arms. The
  normalized variant drew one CPU with `shuf -i 96-191` (144) for both arms.
  The split-counting rerun drew one per arm (115 clean, 97 eager) and ran
  under `timeout -s KILL 1800 /usr/bin/time -v`, which records no memory
  figure when the cap kills `time` itself.
- *Paired nested runs.* Each point runs clean, eager, eager, clean (an AB
  pair followed by a BA pair), each arm a fresh process under
  `/usr/bin/time -f %M timeout -s KILL 1800`. `time` sits outside
  `timeout`, but it reports no usable peak memory for a censored arm. The
  1800 s cap covers the whole process, including tower preparation. When
  the clean arm of the first pair was censored, that pair's eager arm still
  ran and the second pair was not run. Every point at the same or larger
  depth and `m` in the same workload was then skipped in both arms. The
  certification and split-counting sweeps ran one pair per point. Each paired
  driver kept one automatically leased CPU for its whole sequence: CPU 58
  for the T1 runs, and CPU 187 for the T1 split-counting and certification
  runs and for T2 and T3.
- *Unpaired eager runs* (below) draw one CPU per run with `shuf -i 96-191`
  and run under `timeout -s KILL 1800 /usr/bin/time -v`. Peak memory is
  recorded for completed runs only.

**Timers.** The nested executable times three spans separately:

- tower preparation;
- the workload, including encoding and hashing its raw result;
- recursive normalization and retrieval of the cached sign.

Runs take either the `nocert` or the `certify` option. Only `certify` runs
also build the final sign certificate,
replay it and replay the root descriptors. A separate timer covers that
work. Every nested table and list below is from `nocert` runs except the
certification paragraph, which is from `certify` runs. The tower executable
has neither option; those of its sign queries that reach the BKR fallback,
after the constant, endpoint and count-one Sturm paths, produce and replay
query certificates internally. Each nested run prints its sign, normal-form
hash and normal-form length; each five-stage run prints its stage
observations and a fingerprint.
Cross-arm agreement below means that both arms printed the same normal-form
hash and the same sign.

The five-stage, T1 and T2 runs use the generic `ℚ(ε)` base; T3 runs over
`ℚ`. The `ℚ(ε)` gcd is the generic
`RationalFn` normalization, not the ascribed `RationalFn Rat` fast path that
reuses HexPolyZGcd's modular gcd. With that fast path,
[#11687](https://github.com/kim-em/hex-dev/pull/11687) reduced one captured
normalization gcd from 167 s to 2 ms (see also
[#11634](https://github.com/kim-em/hex-dev/issues/11634#issuecomment-7789367877))
and stage r1 to 0.56 s; stage r2 then still does not finish, inside
`inversePolynomial`, the gcd/xgcd over the algebraic tower field (#11687).
The tables and profiles in this section are from those generic-base runs, so
their `ℚ(ε)` gcd shares describe the generic base only. The [paired base comparison](bench-results/real-closure-rat-base/README.md)
reruns the five-stage tower and five T1/T2 points with the base built by
`Context.infinitesimalRat` (`HexRealClosure/RatBase.lean`), which uses the
`RationalFn Rat` operations, against the generic base on main.

Z3 builds all five `tower8` stages in about 7 ms but produces no
certificates. A Hex sign query that falls through the constant, endpoint and
count-one paths builds and replays a query certificate internally, and the
sampled r2 path spends much of its attributable time there. The 7 ms is
therefore not comparable to a Hex time.

### Five-stage tower to an 1800 s cap

Stage r0 took 0.052 s in both arms. Stage r1 took 1.03 s clean and 1.01 s
eager. Stage r2 was censored in both arms, with peak resident memory 80 MB
clean and 86 MB eager. Stages r3 and r4 were not reached.

The r2 span was attributed from the `eu-stack` samples (352 clean, 351
eager), because the shared host forbids `perf` sampling. About half the
samples (53.7% clean, 52.4% eager) end in GMP assembly frames without
unwind information and have no recoverable Hex caller. The table gives the
share of *all* samples whose stack contains each frame, so it describes the
attributable samples only. Categories nest and do not sum.

| Inclusive frame (r2 span) | clean | eager |
| --- | --- | --- |
| Yun `decomposeRaw` (squarefree decomposition of the r2 head) | 46.3% | 47.6% |
| Coefficient zero tests through `signQuery` inside Yun | 45.5% | 47.6% |
| BKR tree build (`buildTree`) | 24.7% | 27.1% |
| Query-certificate production (`certifyPrepared`) | 23.9% | 26.2% |
| Signed remainder chain build | 20.2% | 22.8% |
| Certificate replay (`Replay.check`) | 20.7% | 20.5% |
| Isolation outside Yun | 0 | 0 |
| `RationalFn.commonWith` (`ℚ(ε)` normalization gcd) | 46% | 47% |

Every attributable sample lies in Yun's `monicGcd` over the r1 field. Its
`modInv` multiplies algebraic elements, and each product packs through
`ofPoly`, which computes the product's sign. The sampled sign queries fall
through the constant, endpoint and count-one Sturm paths to the BKR
producer; BKR certificate production and replay appear on that path. The chain build
spends its time in `ℚ(ε)` pseudo-division and normalization gcds. No
attributable sample lies in the root-isolation steps after Yun. The
unattributable half could hold other work.

### Nested radicals

Tower T1 starts from `α₀ = ε` over `ℚ(ε)`, and `α_k` is the positive root of
`X² − (2 + α_{k−1})` for `k = 1..d`. Supporting tower T2 also starts from
`α₀ = ε` and uses heads `X² − (α_{k−1} + 1 + ε)`. Supporting tower T3 is
the `ℚ` family from the nested comparison above: it starts from `α₀ = 1`,
and `α_k` is the positive root of the factor `2X² − α_{k−1}` of the head
`(2X² − α_{k−1})(X − 3)`.

Each level is a genuine quadratic extension:

- **T1.** Let `f(X) = X² − 2`. Then `α_{k−1} = f(α_k)`, so `α_k` is a root
  of `P_k = f^{∘k}(X) − ε`. This is monic of degree `2^k` in `X` and linear
  in `ε` with unit coefficient. As a degree-one polynomial in `ε` over
  `ℚ[X]` with coprime coefficients it is irreducible in `ℚ[ε, X]`. Being
  monic in `X`, it is primitive over `ℚ[ε]`, so by Gauss's lemma it is
  irreducible over `ℚ(ε)`. Hence `[ℚ(ε)(α_k) : ℚ(ε)] = 2^k`. The recurrence
  recovers `α_{k−1}` from `α_k`, so `ℚ(ε)(α_{k−1}) ⊆ ℚ(ε)(α_k)`, and each
  level has degree two over the previous one.
- **T2.** With `g(X) = X² − 1 − ε`, `α_k` is a root of the monic
  `P_k = g^{∘k}(X) − ε` of `X`-degree `2^k`. At `ε = −1` it becomes
  `X^{2^k} + 1`, the cyclotomic polynomial `Φ_{2^{k+1}}`, which is
  irreducible over `ℚ`. A factorization over `ℚ[ε]` into monic factors would
  specialize to one of the same degrees, so `P_k` is irreducible over
  `ℚ(ε)` by Gauss's lemma. The recurrence again gives degree two per level.
- **T3.** `(2α_k)^{2^k} = 2`, so `2α_k` is a root of `X^{2^k} − 2`, which
  is Eisenstein at 2. Hence `[ℚ(α_k) : ℚ] = 2^k`.

Independently, python-flint 0.9.0 factors each `P_k` for `k = 1..5` exactly
in `ℤ[ε, X]` (over `ℚ` for T3) and finds it irreducible of `X`-degree `2^k`.

The main workload is `(1 + α_d)^m / (α_d − 3)` at `m = 2, 4, 8, 16`. The
inversion workload is the inverse of `Σ_{j ≤ m} (j + 1)·α_dʲ`, which is not
a power of `α_d − 3`. In every completed pair both arms printed the same
normal-form hash and sign. The normal form reduces each level modulo the
monic minimal quadratic of its generator. Peak resident memory was 69–79 MB
in every completed paired T1 and T2 run.

T1 main workload (`nocert`), median of the two runs, milliseconds,
clean/eager. All 20 points completed both pairs:

| d | m = 2 | m = 4 | m = 8 | m = 16 |
| --- | --- | --- | --- | --- |
| 1 | 0.61/0.45 | 0.97/0.50 | 2.0/0.70 | 5.2/1.1 |
| 2 | 4.2/2.6 | 7.7/2.8 | 22/3.5 | 84/5.1 |
| 3 | 30/15 | 60/17 | 182/20 | 894/28 |
| 4 | 241/102 | 491/111 | 1622/134 | 8047/170 |
| 5 | 2630/1086 | 5113/1163 | 16364/1237 | 82821/1392 |

Eager/clean falls from 0.74 at `d = 1, m = 2` to 0.017 at `d = 5, m = 16`.
At `m = 2`, each further level from `d = 3` to `d = 5` multiplies the time
by 7–11 in both arms. At `d = 5, m = 16` the clean result keeps 18
coefficients at the top level against eager's 2, and its largest base
coefficient takes 93 bytes against 121. Its encoding takes 26,128 bytes
against 3,441. Eager stores length 2 at every level.

T1 inversion workload (`nocert`), milliseconds, clean/eager. *C* means the clean arm
was censored at 1800 s in the first pair, so the point ran one eager arm and
no second pair. *S* means both arms were skipped as larger than a censored
point:

| d | m = 2 | m = 4 | m = 8 | m = 16 |
| --- | --- | --- | --- | --- |
| 1 | 0.43/0.43 | 1.3/1.2 | 4.3/3.8 | 17.8/15.3 |
| 2 | 6.2/3.3 | 120/30 | 7041/255 | 1,715,578/7048 |
| 3 | 192/37 | C/558 | S | S |
| 4 | C/450 | S | S | S |
| 5 | S | S | S | S |

Completed pairs cover `d = 1, 2` at every `m` and `d = 3` at `m = 2`. The
clean arm's inverse grows much faster than its main workload. At
`d = 2, m = 16` it takes 1,716 s against eager's 7.0 s, with a top-level
stored length of 12 against 2 and 30,829 against 3,514 encoded bytes. This
is unreduced-representative growth: clean inversion runs its gcd on
products whose stored degree follows the operation history, not the field
degree 2. On main `15b9e6f76e`, the generic-base arm of the [paired base comparison](bench-results/real-closure-rat-base/README.md)
takes 2312 ms clean against 633 ms eager at this point (medians of two runs,
a factor of 3.65), with matching normal-form hashes and signs.

Unpaired eager runs (`nocert`) at some skipped points are observations
only, with no ratio. Inversion took 28.9 s at `d = 4, m = 4` and 5.9 s at
`d = 5, m = 2`. It was censored at `d = 4, m = 8` and `d = 5, m = 4`; larger
`m` at those depths was not run.

Certification (`certify`) ran one pair per point on the main
workload at `m = 2`. The certify timer took 8.7/7.4 ms clean/eager at
`d = 1` and 51.6 s/60 ms at `d = 2`. At `d = 3` the clean arm was censored,
and eager took 0.70 s. Both arms were skipped at `d = 4` and `d = 5`. Unpaired
eager `certify` runs took 17.1 s at `d = 4` and were censored at `d = 5`.

T2 (`nocert`) ran at `m = 2` and `m = 16`. Main workload, milliseconds, clean/eager,
both pairs completed:

- `d = 1`: 0.54/0.40 (`m = 2`) and 4.5/1.0 (`m = 16`);
- `d = 2`: 6.2/3.7 and 134/9.0;
- `d = 3`: 118/56 and 4643/134;
- `d = 4`: 3443/1555 and 238,504/4133;
- `d = 5, m = 2`: 157,560/64,265.

At `d = 5, m = 16` the clean arm was censored; the single eager arm took
235 s.

T2 inversion completed both pairs at:

- `d = 1`: 0.40/0.36 ms (`m = 2`) and 16.7/13.4 ms (`m = 16`);
- `d = 2, m = 2`: 13.9/8.7 ms;
- `d = 3, m = 2`: 14.4 s/0.56 s.

The clean arm was censored at `d = 2, m = 16`, where eager took 131 s, and
at `d = 4, m = 2`, where eager took 722 s. Both arms were skipped at
`d = 3, m = 16`, `d = 4, m = 16` and `d = 5`.

T3 runs are `nocert`. At `d = 3, m = 2` the clean arm was censored in the first pair of every
workload, so each point ran one eager arm. Eager took 0.93 s for the main workload and 1.81 s for
inversion. Both arms were skipped at larger `m` and at `d ≥ 4`.
Unpaired eager runs at `d = 4` took:

- 252 s, 280 s and 693 s for the main workload at `m = 2, 4, 8`;
- 239 s, 557 s and 1525 s for inversion at `m = 2, 4, 8`.

Both workloads were censored at `m = 16`. At `d = 5, m = 2` both workloads
were censored, and larger `m` was not run.

### Discarded inversion splits

`inv` inverts by a gcd with the defining polynomial. A nonconstant gcd is a
split of that polynomial: the inverse is then computed against the
complementary factor locally, and the original context is retained.
A local count-only `@[implemented_by]` patch, not in this tree, counted
direct and split inversions.

- **T1 and T2.** The heads are irreducible quadratics, so no inversion can
  split. None did, at any depth or `m`, in either arm.
- **T3, main workload.** The head `(2X² − α)(X − 3)` is divisible by
  `X − 3`. Dividing by `α − 3` takes the monic gcd `X − 3`, a split, while
  the selected root, a root of the quadratic factor, is not 3. This split
  occurs once per division in both arms, including the unpaired eager run
  at `d = 4`.
- **T3, inversion workload.** It never splits: `Σ (j + 1)·Xʲ` is positive
  at 3, so it shares no factor with `X − 3`, and it is nonzero at the
  selected root.
- The censored eager `d = 5` T3 runs had made no split before the cap.

The five-stage tower was rerun to the same cap with this instrumentation,
and both arms gave the same counts. Stage r1 performs 8 direct inversions,
all modulo r0's degree-4 head. Up to the cap, the r2 span performs 9 direct
inversions: 7 modulo r0's head and 2 modulo r1's degree-2 head. No inversion
splits. The stage records reached match the uninstrumented run.

### Certificate share and the one-chain Tarski query

No compiled run without certificates was built. In the five-stage r2
samples, the certificate functions appear in 157 of the 163 attributable
samples clean (157/352 = 44.6% of all samples) and 164 of 167 eager
(164/351 = 46.7%). Those functions are query-certificate production
(`certifyPrepared`, including its query-chain build), replay
(`Replay.check` and everything below it) and `TarskiCertificate.fromChains`.

- Production accounts for 84/92 of those samples, 71/80 of them in the
  query-chain build, and replay for 73/72.
- With about half the samples unattributable, these figures describe frame
  coverage. They are not a bound on the time a certificate-free computation
  would save.
- A certificate-free sign computation would still build the query chain.

The one-chain Tarski root-sum query of
[#12025](https://github.com/kim-em/hex-dev/pull/12025) was measured against
`main` with no HexRealClosure call sites migrated. The runs used fixed
lean-bench runs of the five-stage tower's first one and two stages, over four
rounds alternating AB and BA, on one CPU drawn with `shuf -i 96-191` (186).
The ratios to `main` were 1.01 and 1.00 clean (one and two stages) and 1.01
and 0.99 eager, with identical result hashes. None of the 330 attributable
r2 samples lies in the squarefree chain's build or replay.

HexRealClosure's soundness also uses squarefreeness of its heads:

- `Context.head_squarefree` feeds `sign_change_of_unique_root`;
- `Root.real_squarefree` supplies coprimality in the rational inversion
  proof;
- the isolation, deflation and bound hypotheses rely on it as well.

Under the migration rule (no use of squarefreeness and ratio at most 0.9),
these call sites stay on the current query.

### Normalized first quadratic

Stage r1's defining polynomial is `L·X² + c` with `L = 2ε⁴ − 8ε² + 8 > 0`.
The normalized variant substitutes `Y = L·X`, so r1 is adjoined as the
least root of the monic `Y² + L·c`, whose coefficients are clean. Later
stages use `r₁ = Y·L⁻¹`; the tower and its roots are unchanged.

In the capped run, stage r1 took 1.06 s clean and 1.01 s eager. Stage r2
was censored in both arms, with peak resident memory 85/86 MB. The samples
have the same shape as the baseline:

- every attributable sample (159 of 351 clean, 166 of 352 eager) lies in
  r2's Yun `monicGcd` and `modInv`;
- `signQuery` appears in 43.3%/47.2% of all samples;
- `RationalFn.commonWith` appears in 44.2%/46.6% of all samples.

### Findings

- **T1 main workload.** It completes paired through `d = 5` at every `m`, with matching
  normal-form hashes and signs. Eager is about 60× faster at `d = 5, m = 16`
  (82.8 s against 1.39 s); the gap widens with `m` at every depth and
  generally with depth.
- **T1 clean inversion.** At `d = 2, m = 16` it took 1,715,578 ms in the
  table above, against 84 ms for the clean main workload at the same point,
  and against eager inversion's 7048 ms. On main `15b9e6f76e` it takes
  2312 ms against eager's 633 ms (3.65×) over the generic base. With the
  `RationalFn Rat` base of `a94f6c16a9` it takes 104 ms against 17 ms ([paired base comparison](bench-results/real-closure-rat-base/README.md)).
- **`RationalFn Rat` base.** Every paired point is faster with the
  `RationalFn Rat` base, with identical results. For the five-stage prefix
  the median paired After/Before ratios are 0.51–0.53 through `r₀` (single
  pairs 0.486–0.593) and 0.28 through `r₁` (single pairs 0.265–0.298).
  Paired ratios are 0.0026–0.35 at the T1 and T2 inversion points, 0.11–0.15 for the T2 main workload at
  `d = 4, m = 16`, and 0.72–0.78 for the T1 main workload at `d = 5, m = 16`.
  The full five-stage tower is still killed at 900 s with either base, after
  `r₁` isolation
  ([known limits](#known-limits)).
- **Five-stage tower.** Stage r0 takes 0.05 s and r1 about 1 s in both
  arms. Stage r2 does not finish within 1800 s in either arm, nor with the
  normalized first quadratic. Every attributable r2 sample lies in Yun's
  gcd over the r1 field. BKR certificate production and replay appear on
  that sampled path.
- **Splits.** No inversion splits in T1 or T2, nor in the five-stage
  tower's work before the cap. T3 splits once per division by `α − 3`.
- **#12025.** Without migrated call sites the five-stage prefix gives
  matching result hashes, ratios 0.99–1.01.
- **Certificates.** Certificate production and replay frames appear in
  about 45% of all baseline r2 samples. About half the samples have no recoverable
  Hex caller, so the samples do not bound the saving from dropping
  certificates.

## MetiTarski second-stage scaling

The [degree-ladder protocol and results](bench-results/real-closure-metitarski-scaling/README.md)
measure complete roots of `Y^n + alpha^3 + 1` for n = 3, 5, 7, 9 in the
fixed selected degree-15 predecessor field. Degree three is the exact paper
second input; the higher degrees are a derived family. Setup and an untimed
warm-up precede the measured action. The timer includes complete root
production, its count check, runtime input-prefix extraction/normalization
and the harness consumer; functional equations, serialization and replay
are outside timing.

All 24 points from six fixed trial-major rounds completed and are retained.
Median milliseconds are 213.826, 469.475, 731.902 and 1299.439; corresponding
`time/n^3` values are 7.919, 3.756, 2.134 and 1.782 ms. Descriptor bytes grow from
21,688 to 204,318. The harness verdict is `inconclusive`, with log-log slope -1.404948 for
`time/n^3` against n and no dropped leading points. Degree three already costs
214 ms. Over this threefold degree range, median time grows by 6.08× against
27× for n³. This short range cannot separate a constant term from the
asymptotic order. Its registration does not identify the n³ hypothesis as an
independently derived model or a cited bound. This capture
does not satisfy the Phase 4 exit criterion; its declaration, family and
calibration need investigation under the
[benchmarking policy](../SPEC/benchmarking.md#anti-patterns).
The cause remains unclassified, with investigation tracked in [#10378](https://github.com/kim-em/hex-dev/issues/10378). Possible
causes include a declaration error, family mismatch or a ladder too short to distinguish lower-order terms. The policy
requires investigating the model or family when an operation appears faster
than declared; a short ladder calls for a raised schedule or ceiling with fresh
registration. See [Choosing the complexity claim](../SPEC/benchmarking.md#choosing-the-complexity-claim)
and [Anti-patterns](../SPEC/benchmarking.md#anti-patterns). The retained degree-three
`runMetiSecond` profile has a different timed boundary and source (`52f769a`)
from this scaling capture (`14b03f`); it does not explain this ladder's slope.
Any declaration correction needs an independent counterexample and cost-model
derivation before collecting new measurements, retention of the old declaration
and every sample, and fresh validation. Choosing exponents from observed slopes
is verdict-fitting; relabelling a hypothesis as a cited bound is also a
declaration change.
It cannot turn this earlier inconclusive capture into a pass.

The signal-floor multiplier is 1 rather than the ordinary 10. 22 of 24 measured batches
fall below the ordinary floor. Child-side inner timing avoids
charging spawn time to the operation, but the multiplier-1 exception requires
rungs fixed by the library SPEC. That condition is unmet: the SPEC does not
fix this derived 3/5/7/9 ladder. A permitted unchanged rerun would repeat this
unqualified registration and would not resolve that policy gap. The next
protocol must establish eligibility independently of the observed timings,
or use the ordinary floor with a raised target inner-batch duration, with fresh
validation. Raising rungs or the ceiling is a separate response to a short
asymptotic ladder. Wide ranges and recorded changing host activity also limit
inference; every observation is retained.

The [complete retained capture](bench-results/real-closure-metitarski-scaling-14b03f/README.md)
binds the measured source, all raw timings, seven frozen source snapshots,
functional and measured-input packets, and independent FLINT checks of the
selected predecessor, coefficients, unique odd-radical root, interval,
Thom word and reported multiplicity. The exact negative radical and
closed-form derivative signs establish multiplicity one. Scientific timing is separate from CI's native
fixture/replay and independent oracle checks.

### Representative observations

The `n³` registration is replaced by a descriptive count, the degree-linear
part of the `ℚ(α)` sign calls, under the representative-observation rule. It
uses the ordinary signal floor and a 2-second inner target. The capture above,
its `n³` declaration and its verdict stay as recorded. The
[representative-observation report](bench-results/real-closure-metitarski-dispatch/README.md)
states the current-source bound, including the query-certificate replay and
descriptor encoding inside `roots?`; functional and oracle validation stay
outside the timer. At these sizes the cost is dominated by a fixed number of
full sign determinations over the degree-15 head. The per-degree work is
`O(n)` rational operations on `O(n)`-bit operands, a small additive term. Its fresh capture at `28a7b02` completed all 24 attempts above
the ordinary floor. Medians are 73.0, 74.6, 74.6 and 75.3 ms at degrees 3, 5,
7 and 9, with peak resident memory 76,008–76,980 KiB. Stack samples at
degrees 3 and 9 place nearly all sampled child activity in prepared Sturm
queries over the degree-15 head. The flat medians, with overlapping trial
ranges, are consistent with that account at these sizes. The observations
establish no scaling law and no numerical bound check.

## Phase-4 tower tables

The fixed families below fill the counter, certificate, separated-stage,
trivial-path and isolation rows. They come from the `hexrealclosure_tables`
executable (`bench/HexRealClosure/Tables.lean`). The collector is
`scripts/bench/real_closure_tables.py`, and its raw data is in
[data/real-closure-phase4/](data/real-closure-phase4/).

- **`realcount r`**: degree 8, squarefree, with real roots `1..r` times the
  irreducible quadratics `X² + j`. The real-root count changes together with
  the polynomial's coefficients and root placement.
- **`nondyadic k`**: `∏ (3X - (3i + 4))`, so all `k` roots `i + 4/3` are
  nondyadic.
- **`distinct n`**: `∏ (X - i)`.
- **`algebraic k`**: `∏ (X² - (i + 1 + √2))` over `ℚ(√2)`, with algebraic
  coefficients and `2k` real roots.
- **`depth d`**: `X² - α_d` over the native tower `α₁ = √2`, `αⱼ₊₁ = √αⱼ`.

Every case checks the native root count against the count known from its
construction; these captures add no independent oracle check of root values. The
canonical arm runs `RealAlgebraicPoly.roots` on the same polynomial. Each
timed body reads its inputs from an `IO.Ref`, reruns one production
operation and returns hash 1. Every expected-hash check matched.

The timed captures used lean-bench fixed runs. Each run auto-tuned its batch
to at least 0.2 s, and per-call values are `total_nanos / inner_repeats`. Runs
were trial-major over six rounds, each capture on its own automatically leased
CPU. Arm or stage order was reversed on odd rounds (`ABC`/`CBA`). Every run
completed: 270 compare runs, 780 stage runs, 18 three-arm `distinct10` runs and
24 kernel processes. No run was repeated or excluded.

The shared host's 1-minute load average ranged from 25 to 212 during the
captures. It is recorded per command as context only. The executable SHA-256
is `b2236855a2fc…`; each manifest records the full hash and its source commit.

The captures ran on development commits based on `7e396f64d`. The branch was
then rebased onto a `main` with no changes under the libraries this executable
compiles. Rebuilding the rebased branch reproduced the same executable hash.
The manifests' source commits are the pre-rebase commits; they differ from the
merged ones only by that rebase. Hostnames and home paths in the exports were
replaced with `cloud-desktop`, `$ROOT`, `$DEST` and `$HOME`.

### Native, trivial and canonical complete roots

Values are median ms, with the full range over six rounds in brackets. Ratios
are medians of within-round ratios.

| Case | Degree | Roots / descriptors | Native ms | Trivial ms | Canonical ms | Native/canonical | Trivial/canonical |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| realcount0 | 8 | 0 / 0 | 0.168 (0.163–0.169) | 0.151 (0.150–0.152) | 205 (202–208) | 0.000814 (0.000803–0.000832) | 0.000735 (0.000723–0.000750) |
| realcount2 | 8 | 2 / 1 | 4.03 (3.59–4.11) | 84.1 (83.7–84.7) | 211 (207–213) | 0.0190 (0.0170–0.0199) | 0.398 (0.395–0.406) |
| realcount4 | 8 | 4 / 2 | 8.04 (8.02–9.27) | 94.4 (93.5–96.3) | 292 (287–423) | 0.0278 (0.0190–0.0318) | 0.323 (0.221–0.336) |
| realcount6 | 8 | 6 / 3 | 13.9 (13.4–17.6) | 92.3 (90.4–115) | 488 (482–911) | 0.0279 (0.0193–0.0289) | 0.187 (0.126–0.192) |
| realcount8 | 8 | 8 / 4 | 16.2 (15.8–21.9) | 86.3 (85.3–103) | 845 (825–1025) | 0.0191 (0.0187–0.0214) | 0.102 (0.0997–0.104) |
| nondyadic2 | 2 | 2 / 2 | 0.399 (0.375–0.448) | 4.13 (4.09–4.81) | 3.39 (3.35–3.92) | 0.116 (0.111–0.127) | 1.22 (1.21–1.25) |
| nondyadic4 | 4 | 4 / 4 | 1.83 (1.63–1.95) | 69.0 (68.8–81.7) | 20.7 (20.4–24.0) | 0.0880 (0.0794–0.0896) | 3.35 (3.29–3.41) |
| nondyadic6 | 6 | 6 / 6 | 14.1 (13.0–16.5) | 1123 (1104–1256) | 186 (179–202) | 0.0759 (0.0717–0.0815) | 6.12 (5.90–6.21) |
| nondyadic8 | 8 | 8 / 8 | 69.6 (67.0–78.2) | 10630 (10450–10890) | 1251 (1239–1307) | 0.0555 (0.0534–0.0598) | 8.36 (8.22–8.79) |
| distinct10 | 10 | 10 / 10 | 2290 (2277–2333) | see below | 3878 (3865–3967) | 0.592 (0.574–0.603) | see below |
| distinct12 | 12 | 12 / 12 | 7052 (7014–7675) | see below | 12490 (12430–14490) | 0.564 (0.488–0.615) | see below |
| algebraic1 | 2 | 2 / 2 | 1.44 (1.42–1.56) | — | 16.9 (16.7–17.2) | 0.0855 (0.0837–0.0924) | — |
| algebraic2 | 4 | 4 / 4 | 36.8 (35.6–39.1) | — | 172 (170–184) | 0.210 (0.201–0.228) | — |
| algebraic3 | 6 | 6 / 6 | 93.0 (87.7–97.4) | — | 2183 (2165–2298) | 0.0418 (0.0400–0.0433) | — |
| algebraic4 | 8 | 8 / 8 | 238 (234–256) | — | 15410 (15340–17150) | 0.0152 (0.0149–0.0158) | — |
| depth1 | 2 | 2 / 2 | 1.24 (1.18–1.34) | — | 14.5 (14.5–16.2) | 0.0830 (0.0774–0.0922) | — |
| depth2 | 2 | 2 / 2 | 5.14 (5.10–6.00) | — | 200 (199–221) | 0.0257 (0.0254–0.0272) | — |
| depth3 | 2 | 2 / 2 | 31.3 (31.0–56.2) | — | 8465 (8413–9190) | 0.00370 (0.00366–0.00612) | — |

The trivial route runs only on rational bases, so tower cases have no trivial
arm. Its `distinct` arms were run as separate captures because of their cost:

- **`distinct10`, three arms adjacent over six rounds.** Native 2293 ms
  (2256–2854), trivial 43405 ms (43365–46902), canonical 3898 ms
  (3869–4064). Trivial/canonical was 11.17 (11.12–11.54) and
  native/canonical 0.585 (0.563–0.733). One earlier single trivial run took
  43673 ms and is retained.
- **`distinct12`, trivial only.** The one child process did not finish within
  lean-bench's 300 s wallclock cap (`maxSecondsPerCall`), which covers case
  setup, warmup and the timed call, so it produced no timing. Its export
  status `killed_at_cap` is retained. It shows only that this child did not
  finish in 300 s; it gives no lower bound for one call.

Native complete roots were faster than the canonical backend in every pair of
every case. On these families the gap widens with algebraic coefficients and
depth: at depth 3 native takes 0.37% of canonical time.

The trivial route re-enumerates each selected root through the canonical
backend; this is documented. On the chosen nondyadic and distinct
polynomials, trivial/canonical was 1.22, 3.35, 6.12, 8.36 and 11.2 at 2, 4, 6,
8 and 10 descriptors. Degree and polynomial change along with the descriptor
count, so this is an observation on these inputs, not a per-descriptor
conversion cost. Isolating that cost would need conversion timed on a fixed
head while varying the number of converted descriptors. For realcount,
trivial stayed below canonical and nearly constant across the real-root
counts.

### Certificate sizes and sharing

These figures come from one untimed run per case (`records/emit.stdout`).

- Graph bytes use the `Codec.graph` serialization of `Dag.encode` for each
  descriptor's evidence. The unshared total adds them over descriptors.
- "Distinct graphs" counts distinct encodings.
- Systems are BKR sign-condition systems: row count, denominator bits and
  the largest count entry.

| Case | Descriptors | Distinct graphs | DAG nodes = tree occurrences | Edges | Unshared graph bytes | Max system | Max denominator bits | Max count | Thom lengths |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| realcount8 | 4 | 4 | 4 = 4 | 0 | 7356 | 1 | 1 | 1 | 0 |
| nondyadic6 | 6 | 5 | 26 = 26 | 20 | 208915 | 4 | 3 | 2 | 0, 6 |
| nondyadic8 | 8 | 4 | 92 = 92 | 84 | 1600405 | 12 | 5 | 4 | 0, 8 |
| distinct10 | 10 | 1 | 190 = 190 | 180 | 10965440 | 60 | 23 | 10 | 10 |
| distinct12 | 12 | 1 | 276 = 276 | 264 | 30294108 | 96 | 31 | 12 | 12 |
| distinct14 | 14 | 1 | 378 = 378 | 364 | 77296422 | 140 | 37 | 14 | 14 |
| distinct16 | 16 | 1 | 496 = 496 | 480 | 152688608 | 160 | 40 | 16 | 16 |
| algebraic2 | 4 | 3 | 16 = 16 | 12 | 91552 | 3 | 2 | 2 | 0, 4 |
| algebraic4 | 8 | 5 | 64 = 64 | 56 | 1247016 | 12 | 7 | 4 | 0, 8 |
| depth3 | 2 | 2 | 2 = 2 | 0 | 4215 | 1 | 1 | 1 | 0 |

The records file has every case. In every case, the DAG of one descriptor's
evidence has exactly as many nodes as its tree has occurrences. No subtree
repeats within one certificate, so shared and unshared checking of a single
graph charge the same nodes.

The sharing is across descriptors. Descriptors produced by the same BKR
enumeration carry identical evidence. For `distinctN`, every descriptor has
the same single graph: 16 copies of 9,543,038 bytes, against one shared copy.
`nondyadic8` has eight descriptors but only four distinct graphs.

The stage timings below re-check each descriptor's evidence separately. So
`queries` and `replay` exceed `complete` on `nondyadic8` and `algebraic4`,
where `complete` produced that evidence once per enumeration.

The context signature grows by exactly one level per depth. The
`signatures` capture runs `scripts/bench/RealClosureSignatures.lean`, and its
manifest is retained. At each depth, the literal's level list is its parent's
list with one appended level entry, and the check confirms this for depths 2
and 3.

| Depth | Signature bytes | Appended level bytes |
| --- | ---: | ---: |
| 1 | 1238 | 1219 |
| 2 | 2833 | 1592 |
| 3 | 4759 | 1923 |

So `Sℓ = Sℓ₋₁ + Sℓ,local + 3`, where `Sℓ,local` is the appended level and
the 3 bytes are the list separator. This meets the bound
`Sℓ ≤ Sℓ,local + bℓ*max Sℓ₋₁` with `bℓ = 1` and the separator charged
locally. The parent prefix is stored once, not as nested copies.

The level entry grows with depth (1219, 1592, 1923 bytes) because its
coefficients are elements of the deeper field.

The `replay` column at `depth1`–`depth3` (0.202, 0.312 and 0.498 ms) checks
the two top-level descriptors in an already-built context. It does not replay
the signature prefix.

The replay-time and producer recurrences are measured by three more stages of
the `depth` cases, in a six-round trial-major capture with stage order
reversed on odd rounds
([`stages-depth`](data/real-closure-phase4/stages-depth/manifest.json), source
`ffd0cd6888`, analysis in `stages-depth-analysis.json`), together with
`complete` and `child`:

- `reconstruct` rebuilds the depth-`d` context from its signature through
  `Catalog.reconstruct` on a catalog holding only the rational base, so it
  reads every level's frame (`HexRealClosure/RootFrame.lean`).
- `frame` reads only the top frame over the depth-`(d−1)` context
  (`Context.readFrame`).
- `tower` builds the depth-`d` tower from the rational base.

| Depth | `reconstruct` | `frame` | `tower` | `complete` | `child` |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0.085 (0.083–0.095) | 0.089 (0.085–0.096) | 0.282 (0.261–0.324) | 0.818 (0.784–0.967) | 0.163 (0.161–0.178) |
| 2 | 0.304 (0.293–0.344) | 0.245 (0.233–0.259) | 1.13 (1.07–1.19) | 1.85 (1.70–1.92) | 0.355 (0.334–0.368) |
| 3 | 0.661 (0.641–0.733) | 0.447 (0.421–0.468) | 2.76 (2.62–3.06) | 3.27 (3.18–3.61) | 0.591 (0.567–0.604) |

Values are median ms with the range over six rounds. In every round,
`reconstruct(d) − reconstruct(d−1)` is at most `frame(d)`: 0.210–0.249
against 0.233–0.259 ms at depth 2, and 0.328–0.389 against 0.421–0.468 ms at
depth 3. Depth 1 reconstruction takes about one frame (0.085 against 0.089 ms). So replay time obeys
`Rℓ ≤ Rℓ₋₁ + Rℓ,local` with `bℓ = 1`: the parent prefix is replayed once.
Likewise `tower(d+1) − tower(d)` is at most `complete(d) + child(d)`, the
work of producing the next level over the depth-`d` context: 0.797–0.887
against 0.946–1.145 ms from depth 1 to 2, and 1.523–1.869 against
2.042–2.285 ms from depth 2 to 3. So the producer charges its one child
tower once. `tower`'s step and `complete` both call `Context.roots?` on
`X² − α_d`, which builds both children, and `child` repeats the adjoin work
for both descriptors, so the right-hand side is a conservative empirical
comparator for these rounds, not a bound on the local work. These are
finite-depth checks of the recurrences, not a scaling model.

There are two rejection mutations of `Dag.encode`:

- `dagforward` makes the first split entry reference the last entry, a
  forward reference.
- `dagcycle` makes a split root reference itself.

Both were rejected in every graph where they apply. Single-leaf graphs have
no split entry; the records list how many graphs each mutation applies to.

`Dag.replay?` (`HexSignDet/Dag.lean`) folds over the entries in order
against a memo of earlier entries and never expands a tree. A bad reference
therefore fails at the entry that contains it, after the prefix before it has
been validated.

The timed mutation arms combine work, so they do not isolate that prefix
cost. Each one encodes every descriptor's graph (including descriptors where
no mutation applies), builds the mutation and replays it. Compared with
`dagreplay`, which is encoding plus full replay, the combined forward arm
took 13%, 3.2% and 12% of the time on `nondyadic8`, `distinct10` and
`algebraic4`, and the root-cycle arm 82%, 56% and 88%. To isolate the prefix
cost, time pre-encoded valid and mutated graphs on the same descriptors.

### Separated stage costs

Values are medians over six rounds, in ms. Each stage reruns one operation on
data retained from an untimed complete run, so it is measured directly rather
than by subtraction. Stages overlap with `complete` and with each other: do
not add them.

- **`yun`**: zero-factor removal and `Yun.decomposeRaw`.
- **`isolate`**: `Isolation.dispatch?` per squarefree factor (bounds,
  frontier preparation and capped bisection), without descriptor completion.
- **`prepare`**: `Sturm.prepare` per descriptor domain.
- **`queries`**: every node's Tarski queries, on the retained prepared
  domain and node preprocessing. The body checks only a nonnegative total,
  so it keeps the computation live but does not validate the values; the
  `replay` stage checks the same evidence.
- **`bkr`**: every node's BKR system solve (leaf and scaled).
- **`replay`**: `RawDescriptor.check` on the tree evidence.
- **`dagreplay`**: `Dag.encode` plus `Dag.replay?`.
- **`dagforward` / `dagcycle`**: `Dag.encode` and rejection of the mutated
  graph.
- **`serialize`**: `Tower.rootData` bytes.
- **`child`**: `Context.adjoin?` per descriptor, which builds the selected
  child.
- **`coeffsigns`**: the context sign of each input coefficient.

| Case | `complete` | `yun` | `isolate` | `prepare` | `queries` | `bkr` | `replay` | `dagreplay` | `dagforward` | `dagcycle` | `serialize` | `child` | `coeffsigns` |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| realcount4 | 9.32 | 0.0921 | 2.39 | 0.105 | 0.141 | 0.0047 | 0.286 | 0.325 | n/a | n/a | 0.429 | 0.354 | 0.00021 |
| realcount8 | 15.9 | 0.0603 | 6.54 | 0.112 | 0.145 | 0.0093 | 0.310 | 0.303 | n/a | n/a | 0.542 | 0.406 | 0.00021 |
| nondyadic4 | 1.82 | 0.0254 | 0.343 | 0.120 | 0.154 | 0.0093 | 0.337 | 0.331 | n/a | n/a | 0.549 | 0.407 | 0.00014 |
| nondyadic8 | 67.4 | 0.0683 | 2.30 | 0.694 | 73.3 | 2.03 | 91.6 | 84.5 | 10.8 | 69.3 | 104 | 11.4 | 0.00021 |
| distinct10 | 2355 | 0.0849 | 0.125 | 1.07 | 581 | 33.8 | 728 | 680 | 21.8 | 384 | 892 | 2133 | 0.00025 |
| algebraic2 | 36.0 | 0.408 | 6.58 | 1.70 | 19.2 | 0.226 | 19.1 | 16.1 | 6.14 | 12.7 | 7.36 | 7.13 | 0.000082 |
| algebraic4 | 234 | 0.958 | 28.4 | 7.15 | 316 | 1.21 | 259 | 234 | 28.5 | 205 | 97.4 | 35.8 | 0.00011 |
| depth1 | 1.32 | 0.118 | 0.214 | 0.128 | 0.134 | 0.0047 | 0.202 | 0.185 | n/a | n/a | 0.217 | 0.403 | 0.000075 |
| depth2 | 5.19 | 1.19 | 1.09 | 0.734 | 0.737 | 0.0047 | 0.312 | 0.326 | n/a | n/a | 0.273 | 1.60 | 0.000071 |
| depth3 | 32.7 | 8.77 | 6.55 | 4.99 | 5.00 | 0.0048 | 0.498 | 0.521 | n/a | n/a | 0.369 | 10.5 | 0.000071 |

"n/a" marks cases whose graphs are all single leaves, so no mutation applies.
Those runs time encoding alone (≤ 0.00055 ms). Full ranges are in
`stages-analysis.json`.

On rational multi-root cells, Tarski query production and replay are the
largest separated costs. BKR linear solving stays at or below 3% of
`complete`. Over the tower, every stage that does coefficient arithmetic
grows with depth, `yun` most (0.118 to 8.77 ms), while BKR solving stays
constant.

`child` on `distinct10` (2133 ms) approaches `complete` itself. A sampling
profile (§Single native child preparation) attributes almost all of it to
constructing the generator `X` as a child element. `Element.ofPoly` keeps
the canonical-zero invariant by determining the sign of `X` at the new root.
That uses a fresh BKR sign determination and, before §Single selected-sign
replay, two replay checks of the resulting tree. `Tower.rootData` itself appears in 5 of 284 samples. The
`serialize` stage also runs the byte writer, so its 892 ms is mostly
writing. That is an inference across the two captures; the writer was not
profiled.

Replay through `rational_root%` was measured separately, in fresh
`lake env lean` processes elaborating it. Each process rebuilds the selected
root 1 of `∏_{i ≤ n} (X - i)` on `(1/2, 3/2)`. This module is not a bench
target and imports the Mathlib-based [`KernelReplay.RationalRoot`](../conformance/KernelReplay/RationalRoot.lean) experiment.
The generated modules are retained as `kernel/Replay*.lean.txt`, so the
repository's Lean checks do not treat them as sources.

Profiler totals, median ms with ranges over six rounds; order was reversed on
odd rounds:

| Degree | Profiler "elaboration" | Profiler "type checking" |
| ---: | ---: | ---: |
| 2 | 490 (474–564) | 365 (339–615) |
| 4 | 815 (785–2100) | 630 (618–1015) |
| 8 | 1948 (1900–2583) | 1608 (1578–2275) |
| 16 | 6495 (6294–7930) | 6285 (6145–6440) |

Process wall time, mostly imports, is excluded. The "elaboration" total
covers native production and reduction. It also covers the kernel checks the
macro makes during elaboration (`kernelCheck` through `checkedRecordProof`,
which calls `Kernel.Environment.addDecl` directly). "Type checking" is the
final declaration's kernel check only, so neither column is the whole kernel
replay cost. That column grows 1.7×, 2.6× and 3.9× per doubling of degree over
this range. These are finite-family observations, not a fitted model.

### Single native child preparation

`Tower.Context.adjoin?` (`HexRealClosure/TowerContext.lean`) built the child's
native `Algebraic.Context` twice per root.

- **Cause.** Its `let native` took its instances from the descriptor's
  `Context.Value` wrappers, while the packed child used the chain's own
  instances. The compiler kept two specializations, so each root prepared
  its queries twice.
- **Fix.** `native` now passes the chain's instances explicitly. This is a
  definitional change only: no theorem statement or proof changes. The
  generated C makes one call per child.
- **Counts.** The `counts-after` capture used the after source and was
  compared with the retained `counts3` capture
  (`data/real-closure-phase4/counts3/`).
  - Native child constructions halve in every case.
  - On `distinct10`, Sturm preparations fall from 22 to 12 and count queries
    from 20 to 10.
  - On `depth3`, inversions fall from 1802 to 1510 and polynomial gcds from
    1804 to 1512.
- **Same results.** For all 18 cases, the two executables print identical
  records and counted-result fingerprints (`fingerprints/`, with the
  comparison script).

The collector's `paired` subcommand ran the frozen before and after
executables adjacently, six rounds, alternating `AB`/`BA`, on one leased CPU.
All 168 runs completed, and every expected-hash check matched. The host's
1-minute load average ranged from 41 to 234. Values are median ms with full
ranges; ratios are medians of within-round after/before ratios.

| Case and stage | Before ms | After ms | After/before |
| --- | ---: | ---: | ---: |
| `distinct10` `child` | 2122 (2108–2218) | 2193 (2087–2259) | 1.021 (0.985–1.045) |
| `distinct10` `complete` | 2378 (2266–2555) | 2296 (2236–2755) | 1.001 (0.929–1.078) |
| `distinct12` `child` | 6683 (6605–8084) | 7036 (6505–7596) | 0.993 (0.925–1.114) |
| `distinct12` `complete` | 7181 (6975–9094) | 7018 (6915–7703) | 0.972 (0.847–1.007) |
| `algebraic2` `child` | 6.95 (6.63–7.28) | 3.94 (3.75–4.04) | 0.560 (0.539–0.597) |
| `algebraic2` `complete` | 36.4 (35.5–38.9) | 32.7 (32.2–33.4) | 0.891 (0.840–0.942) |
| `algebraic4` `child` | 35.9 (35.3–37.2) | 22.7 (22.4–23.1) | 0.633 (0.622–0.639) |
| `algebraic4` `complete` | 264 (235–269) | 219 (217–228) | 0.845 (0.818–0.929) |
| `depth1` `child` | 0.413 (0.351–0.423) | 0.199 (0.191–0.237) | 0.514 (0.462–0.653) |
| `depth1` `complete` | 1.20 (1.18–1.28) | 1.11 (1.05–1.26) | 0.923 (0.843–1.063) |
| `depth2` `child` | 1.59 (1.56–1.79) | 0.854 (0.804–0.971) | 0.520 (0.493–0.603) |
| `depth2` `complete` | 5.28 (5.16–5.69) | 4.55 (4.33–4.89) | 0.834 (0.795–0.920) |
| `depth3` `child` | 10.6 (10.1–11.0) | 5.31 (5.10–5.47) | 0.503 (0.467–0.526) |
| `depth3` `complete` | 32.9 (31.4–35.9) | 28.3 (27.2–31.4) | 0.864 (0.840–0.941) |

On the algebraic and depth families, child construction fell to 0.50–0.63 of
its previous time, and every pair improved. Complete roots fell to 0.83–0.92,
with every pair improved except one `depth1` pair. On `distinct10`/`12` the
ratios straddle 1. There the duplicated preparation was cheap (the
`distinct10` `prepare` stage takes 1.07 ms for all ten domains), and the
generator's sign determination dominates. The data are
in [data/real-closure-adjoin-once/](data/real-closure-adjoin-once/).

The `distinct10` `child` profile was taken on the after executable. It has
284 `eu-stack` snapshots of the timed thread, 50 ms apart; `perf` is
unavailable on this host. Inclusive samples by declared name (a caller in a
specialization's suffix is not counted):

| Declaration | Samples |
| --- | ---: |
| `Tower.Context.adjoin?` | 280 |
| `Algebraic.Element.ofPoly` (the generator `X`) | 275 |
| `Algebraic.Context.signQuery` | 275 |
| `SignDet.Descriptor.buildSignsPrepared` | 273 |
| `SignDet.Replay.check`, under the producer `buildPrepared` | 91 |
| `SignDet.Replay.check`, under `Descriptor.checkSigns` | 93 |
| `SignDet.buildTree` | 89 |
| `Tower.rootData` | 5 |

These are diagnostic samples, not timings. `profile-summary.json` and the
compressed raw stacks are retained.

### Single selected-sign replay

`Descriptor.buildSignsPrepared` (`HexSignDet/SelectedSigns.lean`) replayed
every successfully built joint sign-determination tree twice.
`buildPrepared` returns the tree only after `Replay.check` accepts it on the
prepared domain. After row selection and the dimension check,
`Descriptor.checkSigns` then checked the descriptor's shape and context, ran
the same `Replay.check` on the same tree and query list against the
descriptor's head and endpoints, and repeated the row filter. Those are the
prepared domain's fields whenever the domain comes from preparing the
descriptor.

- **Fix.** `Descriptor.buildSigns` and `QueryHandle.buildSigns` now call
  `Descriptor.buildSignsFrom`, which also takes the preparation equation.
  On the successful path the `checkSigns` call is replaced by a proof:
  `Sturm.prepare_eq_some` turns `buildPrepared`'s acceptance proof into the
  replay conjunct, and the row filter's singleton result gives the row
  conjunct.
  `buildSignsPrepared` had no caller left and is removed;
  `buildSigns_prepared` now states `buildSigns qs = buildSignsFrom domain hd qs`.
  The measured executable still contained the unused `buildSignsPrepared`;
  removing it leaves `buildSignsFrom` and its callers unchanged. The generated
  C for `buildSignsFrom` makes no `checkSigns` call.
- **Same results.** For all 18 cases, the two executables exit successfully and
  print identical records and counted-result fingerprints (`fingerprints/`,
  with the comparison script and its log).
- **Profile.** On the after executable (`after2` in the paired manifest,
  SHA-256 prefix `91691f1e7a904baf`), the `distinct10` `child` profile has
  271 snapshots. `Replay.check` appears in 132, all under `buildPrepared`;
  `checkSigns` appears in none.

The paired run used the protocol of §Single native child preparation on all
18 cases: six rounds, alternating `AB`/`BA`, on one leased CPU. The before
executable is that section's after executable. All 432 runs completed, and
every expected-hash check matched. The host's 1-minute load average ranged
from 44 to 286. Values are median ms with full ranges; ratios are medians of
within-round after/before ratios.

| Case and stage | Before ms | After ms | After/before |
| --- | ---: | ---: | ---: |
| `realcount0` `child` | 0.0000374 (0.0000368–0.0000430) | 0.0000378 (0.0000372–0.0000434) | 1.012 (0.989–1.024) |
| `realcount0` `complete` | 0.183 (0.163–0.263) | 0.178 (0.166–0.214) | 0.990 (0.752–1.038) |
| `realcount2` `child` | 0.126 (0.121–0.135) | 0.126 (0.121–0.140) | 1.021 (0.958–1.051) |
| `realcount2` `complete` | 3.89 (3.43–4.56) | 3.31 (3.03–3.78) | 0.850 (0.780–1.004) |
| `realcount4` `child` | 0.198 (0.197–0.232) | 0.220 (0.198–0.247) | 1.033 (1.001–1.251) |
| `realcount4` `complete` | 9.12 (7.96–10.5) | 7.22 (6.46–7.72) | 0.802 (0.707–0.824) |
| `realcount6` `child` | 0.235 (0.225–0.273) | 0.237 (0.231–0.278) | 1.000 (0.974–1.069) |
| `realcount6` `complete` | 14.2 (13.1–16.2) | 11.4 (11.1–12.9) | 0.811 (0.770–0.870) |
| `realcount8` `child` | 0.229 (0.224–0.281) | 0.233 (0.226–0.291) | 1.010 (0.960–1.122) |
| `realcount8` `complete` | 16.0 (15.3–19.0) | 14.2 (13.7–18.7) | 0.886 (0.851–0.985) |
| `nondyadic2` `child` | 0.0597 (0.0590–0.0703) | 0.0604 (0.0593–0.0680) | 1.001 (0.967–1.022) |
| `nondyadic2` `complete` | 0.352 (0.327–0.419) | 0.346 (0.331–0.441) | 0.987 (0.882–1.061) |
| `nondyadic4` `child` | 0.236 (0.232–0.281) | 0.242 (0.240–0.290) | 1.027 (0.963–1.043) |
| `nondyadic4` `complete` | 1.63 (1.43–3.23) | 1.63 (1.45–1.99) | 1.003 (0.615–1.084) |
| `nondyadic6` `child` | 1.85 (1.81–3.94) | 1.85 (1.82–2.61) | 1.003 (0.662–1.025) |
| `nondyadic6` `complete` | 13.0 (12.3–17.8) | 14.0 (13.0–16.4) | 1.028 (0.795–1.186) |
| `nondyadic8` `child` | 10.1 (10.0–13.6) | 10.1 (10.0–12.8) | 0.998 (0.944–1.105) |
| `nondyadic8` `complete` | 66.8 (64.1–109) | 67.5 (65.5–134) | 1.021 (1.004–1.381) |
| `distinct10` `child` | 2125 (2099–2452) | 1437 (1429–1696) | 0.680 (0.655–0.700) |
| `distinct10` `complete` | 2262 (2237–2709) | 1592 (1565–1786) | 0.697 (0.647–0.782) |
| `distinct12` `child` | 7154 (6550–8649) | 4656 (4424–5554) | 0.659 (0.559–0.690) |
| `distinct12` `complete` | 7471 (6923–11147) | 4853 (4826–6192) | 0.694 (0.555–0.715) |
| `algebraic1` `child` | 0.241 (0.238–0.299) | 0.250 (0.239–0.312) | 1.039 (1.006–1.087) |
| `algebraic1` `complete` | 1.21 (1.20–1.47) | 1.26 (1.22–1.51) | 1.032 (1.008–1.080) |
| `algebraic2` `child` | 3.86 (3.73–4.40) | 3.88 (3.71–5.12) | 0.994 (0.956–1.163) |
| `algebraic2` `complete` | 35.2 (32.9–36.7) | 33.7 (32.5–41.8) | 1.005 (0.923–1.137) |
| `algebraic3` `child` | 9.24 (8.68–10.6) | 9.04 (8.66–11.7) | 1.005 (0.931–1.116) |
| `algebraic3` `complete` | 85.2 (80.4–90.7) | 88.2 (82.6–96.9) | 1.039 (0.983–1.118) |
| `algebraic4` `child` | 22.8 (22.2–26.5) | 22.9 (22.6–24.2) | 1.002 (0.915–1.029) |
| `algebraic4` `complete` | 221 (217–247) | 223 (218–269) | 1.015 (0.994–1.089) |
| `depth1` `child` | 0.229 (0.194–0.247) | 0.219 (0.196–0.243) | 1.016 (0.842–1.048) |
| `depth1` `complete` | 1.12 (1.03–1.21) | 1.08 (1.04–1.33) | 0.951 (0.903–1.135) |
| `depth2` `child` | 0.823 (0.799–0.917) | 0.869 (0.805–0.903) | 0.991 (0.973–1.110) |
| `depth2` `complete` | 4.64 (4.35–5.05) | 4.58 (4.30–4.86) | 0.986 (0.963–1.004) |
| `depth3` `child` | 5.20 (4.98–5.56) | 5.46 (5.02–7.47) | 1.052 (1.009–1.344) |
| `depth3` `complete` | 28.4 (25.8–34.0) | 29.0 (26.1–33.4) | 1.032 (0.945–1.101) |

On `distinct10`/`12`, `child` fell to 0.66–0.68 of its previous time and
`complete` to 0.69–0.70, with every pair improved. `complete` on `realcount2`
through `realcount8` fell to 0.80–0.89, with one `realcount2` pair at 1.004.
Those cases return both points and descriptors, and `Root.compare`
(`HexRealClosure/RootOrder.lean`) sorts mixed pairs with
`d.buildSigns [pointQuery x]`; `child` does no such sort. This capture does
not measure that sort's share of the change. The remaining medians lie
between 0.951 and 1.052. In five rows every pair is above 1: `realcount4`
`child` (1.033), `nondyadic8` `complete` (1.021), `algebraic1` `child` and
`complete` (1.039, 1.032), and `depth3` `child` (1.052). Their cause was
not isolated ([known limits](#known-limits)); these rows were neither profiled
nor rerun. As a later
diagnostic only, a counter on `Descriptor.buildSignsFrom` in a build after
the coefficient-height bound (`selected-builds/`, all 19 cases, records
identical to the ordinary run) observes no selected-sign build in `complete`
on `nondyadic8`, `algebraic1` or `depth3`, and 4 on `realcount4`. That build
is not either measured executable, and its `complete` call does not separate
the `child` stage, so it does not attribute the slowdowns.
The data are in
[data/real-closure-replay-once/](data/real-closure-replay-once/).

`distinct10` and `distinct12` reach BKR because their roots have whole-line
descriptors. The `Bounds.find?` policy tries `B = 2^j` for `1 ≤ j ≤ 2(n+1)`.
The strict Cauchy test is `(B - 1)·|aₙ| > |aᵢ|` for every `i < n`, so these
monic inputs need `B > 1 + max |aᵢ|`. The maxima are 12,753,576 for
`distinct10` and 1,931,559,552 for `distinct12`, which need `j = 24` and
`j = 31`, beyond the caps of 22 and 26. The child generator's sign therefore
goes to BKR. `Context.intervalSign?` reads the sign of a linear query such as
`X` from two finite descriptor endpoints, so it cannot apply. `singleSign?`
needs a prepared domain with exactly one root, and each whole-line domain
holds all of them. §Coefficient-height root bound removes this fallback.

### Coefficient-height root bound

SPEC step 1 allows one candidate from a total height estimator after the
dyadic bounds. `Bounds.find?` (`HexRealClosure/Bounds.lean`) now tries
`Bounds.height p = 2 + Σ_{i<n} |aᵢ|` after `2^j`, `1 ≤ j ≤ 2(n+1)`, under the
same strict Cauchy test. It is division-free, and `(B - 1)·|aₙ| ≥ 1 + Σ |aᵢ|`
whenever `|aₙ| ≥ 1`. Yun factors are monic, so every factor that `roots`
isolates now gets a finite bound, in non-Archimedean coefficient fields too.
The companion proves this: `height_check` shows the candidate passes when
`|aₙ| ≥ 1`, and `find?_isSome` and `find?_isSome_monic` conclude that the
search succeeds.
The coefficient fields are generic, with no natural-number height to size a
power of two, so the candidate is this sum rather than the next power of two
above it.

- **Theorems.** `find?_eq`, `find?_exponent`, `find?_none` and the companion's
  `find?_dyadic` now state the extra candidate. The companion adds
  `height_check`, `find?_isSome` and `find?_isSome_monic`. No proof elsewhere
  changed.
- **Fixtures.** The bounds, deflation, isolation, policies, basic and Rioboo
  fixtures are regenerated, and their oracles model the new candidate. Every
  other HexRealClosure, HexRCF, HexSignDet and HexRealAlgebraic emitter
  reproduces its committed fixture. Inputs that now take the height bound are
  named as height cases; whole-line coverage uses inputs with `|aₙ| < 1`.
  The isolation fixture's `height inverse infinitesimal` row, `X - 1/ε`,
  takes the height route, and its oracle requires the bound `2 + 1/ε` with
  every dyadic candidate rejected.
- **Results.** Only `distinct10` and `distinct12` change fingerprints; the
  other 16 cases print identical records and fingerprints. On both, the
  number of roots, their multiplicities and their Thom sign words in output
  order are unchanged, and every root's descriptor interval is now finite:
  `(0, 39916801/2^21)` and `(0, 6227020801/2^25)`, against `(-∞, +∞)` before
  (`distinct-roots.json`, from the Tables `intervals` command). Each interval
  still holds all the roots, because capped bisection stops before separating
  them. It excludes 0, so `intervalSign?` now reads the sign of the generator
  `X`.

The paired run used the same protocol on all 18 cases. The before executable
is the after executable of §Single selected-sign replay. All 432 runs
completed, and every expected-hash check matched. The host's 1-minute load
average ranged from 73 to 293, which includes a full `lake build` of this
tree during part of the run. Values are median ms with full ranges; ratios
are medians of within-round after/before ratios.

| Case and stage | Before ms | After ms | After/before |
| --- | ---: | ---: | ---: |
| `realcount0` `child` | 0.0000435 (0.0000375–0.0000639) | 0.0000447 (0.0000392–0.0000560) | 1.017 (0.848–1.140) |
| `realcount0` `complete` | 0.196 (0.17–0.228) | 0.193 (0.164–0.219) | 0.963 (0.938–1.024) |
| `realcount2` `child` | 0.138 (0.122–0.169) | 0.139 (0.12–0.166) | 0.989 (0.971–1.014) |
| `realcount2` `complete` | 3.77 (3.15–4.30) | 3.92 (3.35–4.33) | 1.004 (0.891–1.321) |
| `realcount4` `child` | 0.224 (0.199–0.262) | 0.219 (0.199–0.265) | 0.999 (0.970–1.020) |
| `realcount4` `complete` | 7.77 (7.30–9.53) | 8.16 (7.26–9.56) | 1.004 (0.905–1.211) |
| `realcount6` `child` | 0.262 (0.227–0.34) | 0.255 (0.23–0.295) | 1.008 (0.868–1.020) |
| `realcount6` `complete` | 12.1 (11.1–14.3) | 11.8 (11.1–14.4) | 1.000 (0.961–1.010) |
| `realcount8` `child` | 0.257 (0.236–0.301) | 0.259 (0.225–0.33) | 1.005 (0.954–1.144) |
| `realcount8` `complete` | 15.4 (13.8–18.0) | 15.1 (13.7–18.3) | 1.002 (0.943–1.021) |
| `nondyadic2` `child` | 0.0682 (0.0622–0.081) | 0.0681 (0.0612–0.0838) | 0.987 (0.957–1.040) |
| `nondyadic2` `complete` | 0.401 (0.35–0.457) | 0.387 (0.328–0.468) | 0.966 (0.915–1.069) |
| `nondyadic4` `child` | 0.276 (0.24–0.316) | 0.272 (0.238–0.362) | 0.982 (0.962–1.146) |
| `nondyadic4` `complete` | 1.86 (1.45–2.16) | 1.81 (1.61–2.89) | 1.057 (0.881–1.342) |
| `nondyadic6` `child` | 2.15 (1.86–2.93) | 2.20 (1.85–2.51) | 1.017 (0.829–1.031) |
| `nondyadic6` `complete` | 16.7 (14.8–18.9) | 15.7 (14.6–20.2) | 0.985 (0.886–1.069) |
| `nondyadic8` `child` | 12.8 (11.0–17.1) | 11.9 (10.7–13.8) | 0.980 (0.740–0.998) |
| `nondyadic8` `complete` | 80.7 (77.4–91.9) | 83.3 (75.9–127) | 1.028 (0.960–1.382) |
| `distinct10` `child` | 1730 (1478–1984) | 67.1 (61.1–81.1) | 0.040 (0.036–0.041) |
| `distinct10` `complete` | 1973 (1728–2461) | 307 (257–440) | 0.156 (0.147–0.179) |
| `distinct12` `child` | 5012 (4527–6212) | 211 (148–265) | 0.041 (0.029–0.048) |
| `distinct12` `complete` | 5265 (4811–6250) | 706 (643–829) | 0.133 (0.123–0.145) |
| `algebraic1` `child` | 0.257 (0.242–0.33) | 0.27 (0.244–0.348) | 1.046 (0.943–1.062) |
| `algebraic1` `complete` | 1.37 (1.23–1.75) | 1.33 (1.21–1.62) | 0.978 (0.777–1.001) |
| `algebraic2` `child` | 4.29 (3.79–5.17) | 4.30 (3.94–5.08) | 0.978 (0.934–1.141) |
| `algebraic2` `complete` | 35.3 (33.0–46.1) | 35.0 (32.2–43.4) | 0.973 (0.941–1.029) |
| `algebraic3` `child` | 9.10 (8.71–11.1) | 9.31 (8.60–12.1) | 1.033 (0.924–1.149) |
| `algebraic3` `complete` | 84.0 (82.5–112) | 84.1 (80.6–112) | 0.988 (0.862–1.013) |
| `algebraic4` `child` | 23.9 (22.5–32.0) | 23.6 (22.7–29.2) | 0.987 (0.911–1.010) |
| `algebraic4` `complete` | 249 (223–273) | 250 (218–365) | 1.002 (0.980–1.353) |
| `depth1` `child` | 0.245 (0.197–0.289) | 0.242 (0.198–0.31) | 1.009 (0.865–1.208) |
| `depth1` `complete` | 1.18 (1.11–1.36) | 1.16 (1.09–1.31) | 1.008 (0.925–1.035) |
| `depth2` `child` | 0.952 (0.842–1.54) | 0.926 (0.808–1.10) | 0.988 (0.714–1.077) |
| `depth2` `complete` | 5.09 (4.40–5.71) | 4.96 (4.32–5.88) | 0.995 (0.931–1.045) |
| `depth3` `child` | 5.87 (5.09–6.71) | 5.85 (5.29–6.66) | 1.014 (0.945–1.075) |
| `depth3` `complete` | 31.1 (26.1–34.2) | 29.3 (27.7–36.1) | 0.997 (0.894–1.087) |

`distinct10` `child` fell to 0.040 of its previous time and `complete` to
0.156; `distinct12` fell to 0.041 and 0.133, with every pair improved. The
other medians lie between 0.963 and 1.057. Among the other cases, every row
has pairs on both sides of 1 except `nondyadic8` `child`, where all six pairs
are below 1 (median 0.980); that case keeps identical fingerprints, so its
descriptors did not change. Only the `distinct` family takes the height
candidate here, and its roots `1..n` all lie on one side of 0. A tower case
whose coefficients force the height bound and whose roots stay clustered
after capped bisection is the `height1000` case below. The data are in
[data/real-closure-height-bound/](data/real-closure-height-bound/).

**Height route with BKR.** `height1000` is `(X - 1000√2)(X - 1000√2 - 1)`
over `ℚ(√2)`, the input of the `towerHeight` Lean test
(`conformance/HexRealClosure/IsolationTests.lean`). Both roots lie beyond
every dyadic candidate, so the factor takes the height bound; capped
bisection spends its 6 nodes and leaves both roots in one cell `(0, u)`,
which BKR completes. The `whole` arm runs the same tower producer under the
whole-line policy: the route this factor took before the height candidate,
without its failed dyadic search. Six rounds, `complete` and `whole`
adjacent, order reversed on odd rounds, one leased CPU; all 12 runs completed
with matching expected hashes, and the host's 1-minute load average ranged
from 182 to 200.

| Arm | Median ms (range) |
| --- | ---: |
| `complete` (height bound, bisection, BKR on the cell) | 4.99 (4.83–5.15) |
| `whole` (whole-line BKR) | 10.8 (10.2–11.5) |

`complete`/`whole` is 0.465 (0.433–0.506), every pair below 1. The counted
runs (`counts2-standard/`, `counts2-whole/`, one later build with a
selected-sign build counter; records identical to the ordinary runs) give
totals for the whole tower `roots` call, including child construction, not
per stage:

| Counter (whole call) | `complete` | `whole` |
| --- | ---: | ---: |
| Bound searches, bisection nodes | 1, 6 | 0, 0 |
| BKR enumerations | 1 | 1 |
| Selected-sign builds | 0 | 2 |
| BKR nodes | 3 | 13 |
| Tarski queries | 8 | 32 |
| Matrix inverses | 2 | 8 |
| Signed remainder chains | 12 | 42 |
| Algebraic zero tests | 767 | 2590 |

Both routes enumerate the factor's roots once. Only the whole-line route makes
selected-sign builds, and its extra BKR work comes with them. This matches
§Single selected-sign replay: a whole-line descriptor cannot read the sign
of the generator `X` from its endpoints, while the finite cell `(0, u)`
excludes 0. These totals do not separate the cost of the bound search and
bisection. The earlier `counts-standard/` and `counts-whole/` captures, from
the timed source and the next commit, are retained and agree on every shared
counter. A height case is timed only after both policies return simple roots
with the same Thom words in order (`checkPolicies`). That check was added
after the timing capture; on the final source both arms pass it. These data are in
[data/real-closure-height-bound/tower/](data/real-closure-height-bound/tower/).

### Inverse divisions and crossing linear signs

Two executable changes in `HexRealClosure/Algebraic.lean` target the
`depth` and `algebraic` families.

- **Inverse divisions.** Element inversion runs gcd and the one-sided extended
  gcd over the predecessor field. Over a tower, each `coeff / lead` in a
  quotient step is itself an inversion one level down. `Scaled.divMod`,
  `Scaled.gcd` and `Scaled.xgcdLeft` invert the divisor's leading coefficient
  once per division; Yun's decomposition uses the same gcd and exact
  divisions. Each returns the same result as the shared `DensePoly` operation
  for the coefficient division `a / b := a * b⁻¹` (`Scaled.divMod_eq`,
  `Scaled.gcd_eq`, `Scaled.xgcdLeft_eq`), so HexPoly is unchanged. The
  companion transports interpretation through that division
  (`Scaled.map_divMod_eq_divMod`, `Scaled.map_gcd_eq_gcd`, `Scaled.interpret_gcd`,
  `Scaled.interpret_bezout`); `cofactor_spec`, `cofactor_constant`,
  `candidate_spec` and `denote_inv` keep their conclusions and no longer take the
  coefficient division hypothesis.
- **Crossing linear signs.** A linear query whose finite endpoint signs are
  strict and opposite has its root `c` inside the interval. If that interval
  holds exactly one root of the squarefree defining polynomial `h`,
  `Context.rootSide` compares the signs of `h(c)` and `h(upper)`. They differ
  exactly when the selected root lies in `(c, upper)`; a zero at `c` means the
  root is `c`. This replaces a prepared Sturm query by two evaluations and one
  predecessor inverse. `Context.rootSide_spec` proves it from the descriptor's
  squarefree head, open interval and nonvanishing endpoints, the cached
  distinct-root count, and polynomial IVT in the real closed field; the
  previous `intervalSign?` branches are unchanged.

All 21 cases print identical `counts` records before and after. The paired
run used the protocol of §Coefficient-height root bound on all 21 cases and
the `child` and `complete` stages. Its before executable is built at
d468c0282, the parent; its after executable is built at the change. All 504
runs completed and matched their expected hashes. The host's 1-minute load
average ranged from 44 to 604. Values are median ms; ratios are medians of
within-round after/before ratios, with full ranges.

| Case | Stage | Before | After | Ratio |
| --- | --- | ---: | ---: | --- |
| `algebraic1` | complete | 1.224 | 1.077 | 0.868 (0.850–2.087) |
| `algebraic2` | complete | 34.77 | 18.87 | 0.552 (0.534–0.605) |
| `algebraic3` | complete | 84.04 | 57.29 | 0.633 (0.577–0.740) |
| `algebraic4` | complete | 233.4 | 203.6 | 0.852 (0.804–2.420) |
| `depth1` | complete | 1.150 | 1.129 | 0.975 (0.891–1.220) |
| `depth2` | complete | 4.544 | 4.179 | 0.920 (0.870–1.734) |
| `depth3` | complete | 26.15 | 18.48 | 0.709 (0.702–0.781) |
| `algebraic2` | child | 4.165 | 2.318 | 0.592 (0.515–0.604) |
| `depth3` | child | 5.223 | 4.052 | 0.788 (0.769–0.834) |

The rational families (`realcount`, `nondyadic`, `distinct`) and `height1000`
have median ratios from 0.92 to 1.07, and every one of their ranges includes 1.

To separate the two changes, two further executables each carry one change
over the parent. Each is built from the change's source with the other
change's executable code reverted; neither source is committed, so these
captures are marked dirty. They are measured on the `algebraic` and `depth` cases (`complete`,
six rounds, same protocol).

| Case | Inverse divisions only | Crossing linear signs only |
| --- | --- | --- |
| `algebraic1` | 1.015 (1.002–1.040) | 0.861 (0.841–0.877) |
| `algebraic2` | 0.994 (0.986–1.007) | 0.553 (0.510–0.583) |
| `algebraic3` | 1.027 (1.001–1.063) | 0.629 (0.612–0.695) |
| `algebraic4` | 1.001 (0.988–1.024) | 0.794 (0.784–0.852) |
| `depth1` | 0.960 (0.920–1.037) | 0.948 (0.869–0.984) |
| `depth2` | 0.967 (0.942–1.006) | 0.912 (0.862–0.952) |
| `depth3` | 0.748 (0.738–0.774) | 0.924 (0.917–0.952) |

The inverse change helps the depth family, where element coefficients are
themselves algebraic. It is 1.5% and 2.7% slower on `algebraic1` and
`algebraic3`. Forming `1 / b` and then `a * (1 / b)` costs one more coefficient
multiplication per division than a coefficient division `a * b⁻¹`; this is an
unprofiled explanation, consistent with short quotients saving few inverses.
The measurements above are of the `a * (1 / b)` form. `Scaled` now scales by
`b⁻¹`, which removes that multiplication. The inverse theorems (`candidate_spec`, `cofactor_spec`, `denote_inv`,
`denote_div` and their tower, root-assembly and Yun consumers), `Context.field`
and `Value` do not take the coefficient division hypothesis. The sign change helps
every algebraic case. The generated-C entry counters of §Operation counters do
not enter either changed site: on `algebraic2`, `algebraic4`, `depth2` and
`depth3` every counter is identical before and after.
The prototype ratios that selected these two changes were measured on
compiled overrides that differ from this code and are not reported. These
data are in [data/real-closure-inverse-sign/](data/real-closure-inverse-sign/).

### Operation counters

The [`counts7` capture](data/real-closure-phase4/counts7/manifest.json), on
the executable built from `b080576470` (measured at `9bf827cc39`, whose
library and driver sources are those of `b080576470`), recompiles Lake's
generated C with entry counters and relinks it. Relinking the unmodified Lake
response file must first reproduce the ordinary executable byte for byte, so
the response file describes that executable. Each Hex object's generated C is
taken from its module's Lake trace, and the unmodified C must reproduce the
linked object byte for byte before its instrumented copy is used. For each case the capture
runs the ordinary and the instrumented binary once. Each prints the case
record and a fingerprint of the counted computation's own result: each root's
multiplicity, plus the size and hash of its child-context signature literal
and encoded value. The two outputs were identical in all 19 cases and in three
further runs: `distinct10` on the whole-line route, and the two driver
exercises `comparison` and `split` (`exercise` in
`bench/HexRealClosure/Tables.lean`), which enter paths no case reaches.

Every counted kind names runs known to exercise its path (`EXERCISED` in
`scripts/bench/real_closure_tables.py`), and the capture fails if the kind
reads zero in one of them that it ran, so a refactor or an inlining that
stops a counter from counting fails the capture instead of shrinking this
table (`TowerTableExerciseTests` and `CountsCommandTests` in
`scripts/bench/test_meti_counts_observer.py`). A kind with several workers
is checked as a whole, so the check does not detect one worker that stops
counting while another still counts. All 31 kinds counted in their runs.

The counters bracket one complete native root computation. Categories nest
(a scaled solve is also a BKR node), so do not add them.

| Case | Bound searches | Cell bisections | Whole-line preps | Completed cells | Sturm prepares | `certifyPrepared` entries | Moment-cache misses | Count queries | BKR enumerations | BKR nodes | Scaled solves | Matrix inverses | Thom comparisons | Descriptor replays | Child adjoins | Poly gcd | Element equality entries | Inversions | Extended gcds | Algebraic sign polys |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| realcount0 | 1 | 0 | 0 | 1 | 1 | 0 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 0 | 0 | 0 |
| realcount2 | 1 | 6 | 0 | 7 | 3 | 1 | 0 | 14 | 0 | 1 | 0 | 1 | 0 | 1 | 1 | 2 | 0 | 0 | 0 | 2 |
| realcount4 | 1 | 8 | 0 | 9 | 5 | 2 | 0 | 19 | 0 | 2 | 0 | 2 | 0 | 2 | 2 | 2 | 0 | 0 | 0 | 4 |
| realcount6 | 1 | 13 | 0 | 14 | 7 | 3 | 0 | 30 | 0 | 3 | 0 | 3 | 0 | 3 | 3 | 2 | 0 | 0 | 0 | 6 |
| realcount8 | 1 | 18 | 0 | 19 | 9 | 4 | 0 | 41 | 0 | 4 | 0 | 4 | 0 | 4 | 4 | 2 | 0 | 0 | 0 | 8 |
| nondyadic2 | 1 | 3 | 0 | 4 | 3 | 2 | 0 | 9 | 0 | 2 | 0 | 2 | 0 | 2 | 2 | 2 | 0 | 0 | 0 | 4 |
| nondyadic4 | 1 | 8 | 0 | 9 | 5 | 4 | 0 | 21 | 0 | 4 | 0 | 4 | 0 | 4 | 4 | 2 | 0 | 0 | 0 | 8 |
| nondyadic6 | 1 | 14 | 0 | 15 | 7 | 4 | 33 | 35 | 1 | 15 | 5 | 10 | 1 | 4 | 6 | 2 | 0 | 0 | 0 | 12 |
| nondyadic8 | 1 | 18 | 0 | 19 | 9 | 2 | 69 | 45 | 2 | 32 | 14 | 18 | 6 | 2 | 8 | 2 | 0 | 0 | 0 | 16 |
| distinct10 | 1 | 22 | 0 | 23 | 11 | 0 | 164 | 55 | 1 | 19 | 9 | 10 | 21 | 0 | 10 | 2 | 0 | 0 | 0 | 20 |
| distinct12 | 1 | 26 | 0 | 27 | 13 | 0 | 246 | 65 | 1 | 23 | 11 | 12 | 28 | 0 | 12 | 2 | 0 | 0 | 0 | 24 |
| algebraic1 | 1 | 1 | 0 | 2 | 3 | 2 | 0 | 5 | 0 | 2 | 0 | 2 | 0 | 2 | 2 | 2 | 329 | 9 | 8 | 975 |
| algebraic2 | 1 | 10 | 0 | 11 | 5 | 2 | 17 | 25 | 1 | 9 | 3 | 6 | 1 | 2 | 4 | 2 | 3714 | 62 | 37 | 10686 |
| algebraic3 | 1 | 14 | 0 | 15 | 7 | 4 | 25 | 35 | 1 | 15 | 5 | 10 | 1 | 4 | 6 | 2 | 8609 | 125 | 46 | 30152 |
| algebraic4 | 1 | 18 | 0 | 19 | 9 | 4 | 51 | 45 | 1 | 19 | 7 | 12 | 5 | 4 | 8 | 2 | 21773 | 329 | 81 | 90632 |
| depth1 | 1 | 1 | 0 | 2 | 3 | 2 | 0 | 5 | 0 | 2 | 0 | 2 | 0 | 2 | 2 | 2 | 329 | 9 | 8 | 975 |
| depth2 | 1 | 1 | 0 | 2 | 3 | 2 | 0 | 5 | 0 | 2 | 0 | 2 | 0 | 2 | 2 | 2 | 2169 | 20 | 18 | 2799 |
| depth3 | 1 | 1 | 0 | 2 | 3 | 2 | 0 | 5 | 0 | 2 | 0 | 2 | 0 | 2 | 2 | 2 | 6314 | 32 | 29 | 5385 |
| height1000 | 1 | 6 | 0 | 7 | 3 | 0 | 8 | 15 | 1 | 3 | 1 | 2 | 1 | 0 | 2 | 2 | 904 | 18 | 18 | 1898 |
| distinct10, whole line | 0 | 0 | 1 | 0 | 11 | 1680 | 164 | 10 | 1 | 229 | 109 | 120 | 21 | 0 | 10 | 2 | 0 | 0 | 0 | 20 |

"Element equality entries" adds entries to the structural `DecidableEq`
instance and to semantic `Element.equal`, on whatever pairs production
compares; it is not a count of zero tests alone. "Poly gcd" counts polynomial
gcd runs, including Yun's monic `Scaled` gcds, and "Extended gcds" counts runs
of the one-sided extended gcd that element inversion uses.

The bounded route bisects through `Frontier.advance?`, which splits each
selected cell once, so cell bisections and bisection nodes are equal; the
table shows one of them. Compiled completion (`Route.completeImpl`) completes
every cell through `Isolation.completeCellWith`, which shares one moment cache
across the cells of a head: an unresolved cell is enumerated by
`Descriptor.buildRootsWith`. "Moment-cache misses" counts the rows whose
reduction and chain the cache computes (`MomentCache.Entry.make`); rows found
in the cache are not counted, and every row of a cached BKR node then builds
its endpoint-specific Tarski certificate by `TarskiCertificate.fromChains`
without an entry. "`certifyPrepared` entries" counts the Tarski certificates
built without the cache (`Sturm.certifyPrepared`). The two columns are
different units, and neither counts the Tarski certificates of cached
nodes.

Bound search is counted at `Bounds.find?`, which tests its dyadic candidates
inline, so individual bound attempts are not counted. By construction, at
most `2*(deg+1)` dyadic candidates and then one coefficient-height candidate
are tried. The other observability limits:

- Rational coefficient signs (`Sturm.orderSign`) are inlined at every use,
  so they have no entry to count.
- `Isolation.Root.compare` (`HexRealClosure/RootOrder.lean`) orders two
  points by the sign of their difference, a root and a point by a separating
  descriptor endpoint or else one selected-sign build (counted with every
  other selected-sign build as `selected_sign_builds` in the manifest), and
  two monic linear
  heads by their constant coefficients; it compares one monic linear head as
  its exact point. The point difference and linear-head routes, and the
  separating-endpoint (`Root.pointOrder?`) and root–point (`Root.comparePoint`)
  entries, are not counted. Two other descriptors are compared by full Thom
  words (`Thom comparisons`), then by disjoint isolating intervals
  (`Root.intervalOrder?`, not counted), then by the common-product comparison
  below.

A comparison of two selected roots that neither full Thom words nor disjoint
isolating intervals decide falls through to `Descriptor.buildComparison`,
which re-encodes both roots on a squarefree common product through
`Descriptor.buildReencoding` (`HexSignDet/Compare.lean`). Both counts are
zero in every case: these families never reach the common-product comparison
or re-encoding. The `comparison` exercise, which orders the roots of the two
squarefree factors of `(X² − 2)(X² − 3)²`, makes 2 common-product comparisons
and 4 re-encodings. Likewise no inversion in these families splits by a
nonconstant gcd with the defining polynomial (`Element.inverseFactors`); the
`split` exercise, which inverts `α² − 3` at `α = √2` over the head
`(X² − 2)(X² − 3)`, makes one split.

Against the SPEC's outer bounds:

- Each case runs one bound search per squarefree factor.
- Bisected cells never exceed the frontier cap `2*(deg+1)`. The cap is
  reached by `realcount8`, `nondyadic6`/`8` and `algebraic2`–`4`, which then
  complete the pending cells.
- With the [coefficient-height bound](#coefficient-height-root-bound),
  `distinct10` and `distinct12` take the bounded route: 22 and 26 bisected
  cells, then one BKR enumeration of the remaining unresolved cell with 164
  and 246 moment-cache misses. On the whole-line route `distinct10` runs one
  BKR enumeration over the whole line with 164 moment-cache misses and 1680
  `certifyPrepared` entries.

Child adjoins equal the number of selected descriptors (§Single native child
preparation). Over the tower, inversions grow from 9 to 20 to 32 and extended
gcds from 8 to 18 to 29; algebraic sign polynomials grow from 975 to 2799 to
5385. These counts bracket the whole complete-roots computation, so they do
not attribute that growth to individual stages.

These are finite-family counts: they explain the timings above but do not
fit an asymptotic model.

#### Integer operand sizes

The same [`counts7` capture](data/real-closure-phase4/counts7/manifest.json)
links an observer (`scripts/bench/ffi/tables_counts.c`) that wraps, at link
time, the GMP arithmetic and comparison entry points the Lean runtime calls:
addition and subtraction, multiplication, division, shifts, gcd and extended
gcd, powers, bitwise operations and comparisons (`mpz_cmp`, `mpz_cmp_si`,
`mpz_cmp_ui`; the runtime references no `mpz_cmpabs`). Inside the counted
region it records, per family, the calls, the bit size of every integer
operand, including the machine-word operand of the `_ui` and `_si` entry
points, the largest operand and a histogram over power-of-two bounds. A shift
count is a bit count, not an integer operand, and is not recorded. The
collector fails a capture in which `distinct10` records no call in a family
other than the bitwise one; `counts7` records all of them, and no run calls
the three wrapped bitwise entry points (`mpz_and`, `mpz_ior`, `mpz_xor`). The runtime's other GMP entry points (conversions, size
and bit queries, copies, string conversion) are not wrapped.

`counts7` was produced at `9bf827cc39` by observer blob `dc747a23`
(`observer_sha256` in the manifest is the SHA-256 of that source). The
observer and collector changed after it in three behaviour-preserving ways:
the observer reads operands through GMP's own `__mpz_struct` from `gmp.h`
instead of a private struct of the same layout, the collector hashes the link
inputs before the control link, and it rechecks the executable's digest
against its provenance record. The first removes a C strict-aliasing violation
in the observer's operand reads. Three checks cover `counts7`, each for a
different property:

- Aliasing: compiling the current observer with the capture's flags
  (`-O3 -std=c11`, the capture's `labels.h`) gives `.text` and relocations
  byte-identical to the old blob's, so the old operand reads compiled to the
  same machine code as the corrected ones.
- Functional records: in all 22 runs the ordinary and instrumented stdout
  records are byte-identical (`record_identical` in the manifest).
- Tables: the operand table below and the operation-counter table above were
  recomputed from the archived stderr independently of the collector, and all
  580 cells match the manifest.

Two limits bound what this measures:

- **Scalars.** Lean keeps natural numbers below `2^63` and integers within
  `±2^31` (from `−2^31` to `2^31 − 1`) as unboxed scalars and does most arithmetic on them inline, without
  GMP. The maxima are exact over the wrapped calls and lower bounds overall.
- **Scope.** The record covers the wrapped calls in the bracketed
  complete-roots computation: root isolation, Sturm and BKR certificates,
  element arithmetic and serialization of the produced roots alike. It does
  not separate the operands of certificate arithmetic from the rest.

| Case | Wrapped calls | Operands | Above 64 bits | Largest add | Largest mul | Largest div | Largest shift | Largest gcd | Largest cmp |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| realcount0 | 6277 | 10120 | 0 | 49 | 49 | 43 | 11 | 43 | 49 |
| realcount2 | 51243 | 82666 | 142 | 67 | 67 | 122 | 31 | 122 | 122 |
| realcount4 | 71137 | 115633 | 541 | 106 | 105 | 188 | 31 | 188 | 188 |
| realcount6 | 100699 | 165830 | 2605 | 139 | 139 | 219 | 31 | 219 | 212 |
| realcount8 | 112270 | 184662 | 4930 | 137 | 137 | 120 | 31 | 120 | 137 |
| nondyadic2 | 9000 | 14401 | 0 | 10 | 2 | 0 | 0 | 10 | 0 |
| nondyadic4 | 44897 | 71871 | 0 | 35 | 33 | 0 | 3 | 35 | 35 |
| nondyadic6 | 327822 | 527954 | 486 | 82 | 79 | 67 | 31 | 82 | 82 |
| nondyadic8 | 1271052 | 2100247 | 12463 | 157 | 156 | 138 | 31 | 157 | 157 |
| distinct10 | 5037301 | 8638506 | 719332 | 399 | 399 | 399 | 31 | 399 | 399 |
| distinct12 | 12384354 | 21733073 | 3175887 | 709 | 705 | 709 | 31 | 709 | 709 |
| algebraic1 | 12562 | 20100 | 0 | 3 | 2 | 0 | 0 | 3 | 0 |
| algebraic2 | 320191 | 512354 | 0 | 47 | 47 | 44 | 15 | 47 | 45 |
| algebraic3 | 1019003 | 1634530 | 2015 | 117 | 131 | 132 | 30 | 132 | 117 |
| algebraic4 | 3542533 | 5816052 | 124750 | 363 | 372 | 372 | 31 | 372 | 363 |
| depth1 | 12462 | 19940 | 0 | 3 | 2 | 0 | 0 | 3 | 0 |
| depth2 | 16722 | 26756 | 0 | 3 | 2 | 0 | 0 | 3 | 0 |
| depth3 | 28932 | 46292 | 0 | 5 | 2 | 0 | 0 | 5 | 0 |
| height1000 | 89717 | 146146 | 0 | 42 | 42 | 34 | 10 | 42 | 42 |
| distinct10, whole line | 43662456 | 74674769 | 4214385 | 399 | 399 | 399 | 31 | 399 | 399 |

In the `distinct` and `algebraic` families the largest recorded operands
grow with the number of roots isolated together: 399 and 709 bits at
`distinct10` and `distinct12`, and 47, 132 and 372 bits from `algebraic2` to
`algebraic4`. Elsewhere the maxima do not grow monotonically: in the
`realcount` family they are 219 bits at six roots and 137 at eight. In the
depth cases no recorded operand reaches `2^63`. The whole-line route of
`distinct10` makes about nine times the wrapped calls of the bounded route,
with the same largest operand.

#### Changes from the earlier counter captures

The earlier `counts3` capture (source `a78a83588d`, 18 cases) is retained, as
are `counts4` (source `fd31e944d1`), which counted the comparison and
re-encoding entries above but whose worker table no longer matched the
compiled paths, and `counts5` and `counts6` (sources `b080576470` and
`fb0849f987`), which have every entry count of `counts7` but one Tarski
column and fewer operand wrappers. Each large change from `counts3` is either
a producer change or a counting gap that `counts5` closed. Producer-change
attributions are from code and history, not measured at intermediate
commits.

- **Polynomial gcds, extended gcds and inverse splits** (`algebraic1`: 26 gcds
  and 24 extended gcds and splits before; 2, 8 and 0 now). Counting gap and
  producer change. [#11746](https://github.com/kim-em/hex-dev/pull/11746) and
  [#11760](https://github.com/kim-em/hex-dev/pull/11760) moved Yun's gcd and
  inversion's extended gcd to the `Scaled` gcds, which `counts4` did not count
  and `counts5` and later captures do. Inversion now runs the extended gcd against the
  defining polynomial first and splits only when that gcd is not constant
  ([#11717](https://github.com/kim-em/hex-dev/pull/11717)), so no inversion in
  these families splits. [#11292](https://github.com/kim-em/hex-dev/pull/11292)
  inverts once per division and [#12013](https://github.com/kim-em/hex-dev/pull/12013)
  inverts a linear remainder by pseudo-division without an extended gcd, so
  inversions fall from 24 to 9 and extended gcds are fewer than inversions.
- **Sturm preparations, chains and queries in the rational families**
  (`realcount8`: 92 Sturm preparations, 135 chains, 43 Tarski and 107 count
  queries before; 9, 9, 4 and 41 now). Producer change: the ordered bisection
  frontier reuses the frontier's chain for both halves of a cut
  ([#11570](https://github.com/kim-em/hex-dev/pull/11570)) and transports
  pending counts across root cuts
  ([#11591](https://github.com/kim-em/hex-dev/pull/11591)), and query one
  reuses the prepared squarefree chain
  ([#11694](https://github.com/kim-em/hex-dev/pull/11694),
  [#12062](https://github.com/kim-em/hex-dev/pull/12062)).
- **Child adjoins halve, to one per selected descriptor.** Producer change:
  each child is built once and its selected signs are replayed once
  ([#11264](https://github.com/kim-em/hex-dev/pull/11264),
  §Single native child preparation). In the `realcount` family BKR nodes,
  solves and matrix inverses fall with them, to one per descriptor
  (`realcount8`: 17 before, 4 now).
- **`distinct10`/`12` switch from the whole-line fallback to bisection.**
  Before, `distinct10` had 1844 Tarski queries and no bisected cell and
  `distinct12` 3270 and none; now they bisect 22 and 26 cells and have 164
  and 246 moment-cache misses, with no `certifyPrepared` entry, and their BKR
  nodes fall from 229 to 19 and from 323 to 23. Producer change: the
  coefficient-height bound
  ([#11264](https://github.com/kim-em/hex-dev/pull/11264)) gives these heads a
  finite bound, and the remaining unresolved cell is enumerated with the moment
  cache of [#11749](https://github.com/kim-em/hex-dev/pull/11749). The
  whole-line run reproduces the earlier route's 229 BKR nodes, 109 scaled
  solves and 120 matrix inverses. Counting gap closed in `counts5`: the
  moment-cached enumeration, nodes and cache misses (`buildRootsWith`,
  `buildNodeWith`, `MomentCache.Entry.make`), which `counts4` read as zero.
- **Completed cells** (`counts4` read 4 on `realcount8`, `counts3` 19).
  Counting gap: `counts4` counted `completeCell`, which compiled completion
  now enters only for singleton cells; `counts5` and later captures count
  `completeCellWith`, giving 19.
- **Cell bisections.** The `counts3` worker, `Cell.bisect?`, was replaced by
  `Frontier.bisect?` in [#11591](https://github.com/kim-em/hex-dev/pull/11591),
  and that by `Frontier.split?` in
  [#11759](https://github.com/kim-em/hex-dev/pull/11759); `counts4` and later
  captures count `Frontier.split?`.
- **Element equality entries and algebraic sign polynomials.** With
  inversions falling (above), sign polynomials fall in every tower case
  (`algebraic4`: 108,972 before, 90,632 now; `depth3`: 19,799 and 5,385), and
  equality entries fall in the depth cases (`depth3`: 17,447 and 6,314) and
  at `algebraic1` (361 and 329). In `algebraic2`–`4` equality entries rise
  instead (`algebraic4`: 17,607 and 21,773). The rise is not attributed to a
  producer change. The counter's workers (`Element.equal` and the structural
  `DecidableEq` instance) are unchanged since the `counts3` source, and the
  plausible contributors are
  [#11717](https://github.com/kim-em/hex-dev/pull/11717),
  [#11746](https://github.com/kim-em/hex-dev/pull/11746)/[#11760](https://github.com/kim-em/hex-dev/pull/11760),
  [#12013](https://github.com/kim-em/hex-dev/pull/12013),
  [#12075](https://github.com/kim-em/hex-dev/pull/12075) and
  [#11264](https://github.com/kim-em/hex-dev/pull/11264). A paired capture of
  these cases ([`algebraic-paired`](data/real-closure-phase4/algebraic-paired/README.md);
  Before `a78a83588d`, the `counts3` source, After `597939e900`; six trials
  alternating `AB`/`BA` on one leased CPU per case, 1-minute host load 64–89) finds
  the current executable faster in every pair: After/before median ratios
  (ranges) are 0.295 (0.269–0.323) for `child` and 0.385 (0.375–0.391) for
  `complete` at `algebraic2`, 0.316 (0.298–0.341) and 0.456 (0.432–0.479) at
  `algebraic3`, and 0.472 (0.463–0.494) and 0.624 (0.610–0.629) at
  `algebraic4`. The arms differ in toolchain v4.35.0-rc3 → v4.37.0 as well as
  source, so the ratios do not separate the producer changes from the
  toolchain.
- **Thom comparisons** (`distinct10`: 38 before, 21 now). Producer change:
  root descriptors are sorted by Thom merge sort
  ([#12075](https://github.com/kim-em/hex-dev/pull/12075)).
- **Dropped kinds.** The generic and `RationalFn` gcd kinds of the MetiTarski
  capture (`xgcd`, `pseudoGcd` and the `With` variants) are entered by no
  tower-table run, so `counts5` and later captures do not count them.

## Infinitesimally close roots

After `Context.queryPoly`, a constant query takes its coefficient sign. A
linear query can be decided from its two finite endpoint signs, even when the
descriptor interval contains several roots, and with strictly opposite signs
and root count one the endpoint path can also call `rootSide`. If the endpoint
path fails and the prepared interval has root count one, one Sturm–Tarski query
decides the sign. Every other nonconstant query goes to BKR sign determination
on the descriptor's Thom queries plus the reduced query
(`HexSignDet/SelectedSigns.lean:192`).

The count-one paths are therefore unavailable when no element of the
coefficient field lies between the selected root and another root of the
defining polynomial. Over `ℚ(ε)` with `ε` a positive infinitesimal, a nonzero finite
element can be written `εᵏ a(ε)/b(ε)` with `k ≥ 0` and `a(0) b(0) ≠ 0`; its
standard part is `0` for `k > 0` and the rational `a(0)/b(0)` for `k = 0`. Any
field element between two finite roots that differ by an infinitesimal has
their common standard part, so two roots that differ
by an infinitesimal and share an irrational standard part cannot be
separated, while roots such as `±√ε`, with standard part zero, are separated
by `0`. `Element.ofPoly` packs the result of every field operation that calls
it, using the sign both to choose the canonical zero representation and to
cache the sign of a nonzero value. So the BKR fallback can run for operations
in such a context and, through their coefficient arithmetic, in every
extension built over it.

The five-stage tower's first stage is the archived `tower8` polynomial
`(X² − 2)((X − ε)² − 2)`. Its least root `−√2` shares the descriptor interval
`(−91/64, −45/32)` with `ε − √2`; the two roots belong to different
irreducible factors over `ℚ(ε)`. This disables the count-one Sturm path,
so `r₀` queries that reach that branch fall back to BKR. In the 300 s
instrumented eager run, the
timed `r₁` stage, including descriptor selection and context construction,
took 3.6 s, and the `r₁` counter window logged seven completed `r₀`
BKR calls totalling 3.5 s. At the final retained snapshot of the 1800 s run,
completed `r₀` BKR calls during `r₂` totalled 1504.5 s, with a cumulative
mean of 10.6 s per call. In a separate probe run capped at 300 s, at
its final retained snapshot, the moments for the query and its square
dominate re-timed moment-certificate construction
([attribution](bench-results/real-closure-tower/attribution/README.md)).

Neither of the following changes has an end-to-end timing:

- Reusing descriptor-only BKR work across queries. The probe classified the
  subtrees without the new query and the moments with zero exponent on it.
  They are about 6% of re-timed moment construction in the probe's `r₁`
stage-end dump and about 0.5% in its final `r₂` snapshot (both probe runs
capped at 300 s).
- Adjoining by a factor that contains the selected root. The displayed
  factorization identifies `X² − 2` as the factor containing the selected
  root; its other root lies outside the descriptor
  interval, so adjoining by it would enable the count-one path; the
  performance effect is unmeasured. In general a suitable factor may come
  from the input or a targeted split. One general route over `ℚ(ε)` clears
  denominators, takes the primitive part in `X` and uses bivariate integer
  factorization, which `HexRealClosure` does not consume; from `r₁` on the
  factorization would be over algebraic extensions of `ℚ(ε)`. Specialization
  at `ε = 0` merges the two factors into `(X² − 2)²`, so it gives no coprime
  split to lift.

This is a limitation of the current implementation whenever a selected
root's descriptor interval must contain another root of the defining
polynomial. Computing signs only when they are required is an open,
unmeasured alternative; packing would still need exact zero detection.

### Diagnostic with separated `r₀` roots

This diagnostic is not the Phase-4 tower and is outside decision D-D. It
replaces `r₀` by `(X² − 2)((X − ε)² − 3)`, whose roots `ε − √3`, `−√2`,
`√2`, `ε + √3` have distinct standard parts, and reuses the driver's
polynomial formulas for `r₁`–`r₄`, evaluated at the diagnostic's preceding
roots ([declaration, results and counters](bench-results/real-closure-tower/diagnostic-r0/README.md)).
One instrumented run per arm on one leased CPU, 1800 s cap each:

- At `r₀` and `r₁` each selected descriptor interval contains one root of
  its context's defining polynomial, and no completed `Context.signPoly` BKR fallback is
  logged. Both arms complete `r₁`, with stage durations of 3.90 s clean and
  0.31 s eager, against archived `r₁` stage durations of 6.86 s and 3.56 s
  in unpaired runs with different instrumentation;
  the modified root changes the downstream inputs, so this comparison does
  not isolate the effect of avoiding BKR.
  The arms' `r₀` and `r₁` stage payloads are identical.
- Neither arm logs completion of `r₂`, and neither final snapshot contains a
  completed Yun timer. Count-one Sturm–Tarski sign queries at `r₀` with
  two enclosing `signPoly` calls total 1245.6 s over 183 calls in the eager
  arm and 165.5 s over 94 calls in the clean arm: inclusive totals at each
  arm's final retained snapshot, cumulative since the `r2-pre` dump, over
  different observation windows. In the eager arm's final snapshot this is the largest
  inclusive total among the timed `signPoly` branches.
- The final retained clean snapshot is about 438 s after the first.
  In a separate 900 s clean rerun with a stack of open timers, one `r₀`
  product is still open at the last stack sample, 401 s after it started
  ([stall](bench-results/real-closure-tower/diagnostic-r0/stall/README.md)).
  The stack places the product inside an `r₁` interval-sign test.
  From the source, it is one of that test's `r₀` multiplications. In a separate capture of a product with matching size summaries, both operands are the same stored
  `r₀` value, of degree 10 in `r₀`'s variable; the clean arm does not
  reduce stored values. Its `ℚ(ε)` coefficients are reduced, share a
  denominator of `ε`-degree 30 and reach 119 bits.
- A scratch replacement for that product clears denominators, multiplies
  in `ℚ[ε][X]` without polynomial gcds and normalizes each of the 21 output
  coefficients once. In one clean run with a 900 s cap, the `r₀` and `r₁`
  stage payloads are unchanged and `r₁` takes 3.42 s, against 3.97 s in a
  concurrent unpaired run without the replacement. `r₂` still does not
  complete, and a product with the same operand sizes is again open at the
  last sample.
- On the captured operands, neither the production product nor the
  replacement reports a completed product before its 1200 s command cap (both exit by timeout). In separate measurements, the cleared
  convolution takes 0.17 s, and the first full output normalization, of a
  degree-56 numerator against a coprime degree-60 denominator (gcd, exact
  divisions and monic scaling), takes 168 s. The production product's
  internal split was not timed. The runs with operand sizes used `DESCGCD=0`,
  so the size describer ran no gcd inside the timed products.

### Status of the limitation

The Phase-4 tower keeps the limitation above: `r₀`'s selected root shares its
descriptor interval with a second root, so its `r₀` sign queries that need
a count-one interval fall back to BKR. The separated-`r₀` diagnostic removes
that fallback and exposes the `ℚ(ε)` normalization cost instead. #11687
computes the monic gcd of compiled `RationalFn Rat` arithmetic through the
modular `ℤ[x]` gcd; on the captured degree-56/degree-60 input above, full
normalization takes 2 ms instead of 167 s (see also
[#11634](https://github.com/kim-em/hex-dev/issues/11634#issuecomment-7789367877)).
In a measurement tree whose tower base is declared as `RationalFn Rat`, with
a 900 s cap, `r₁` takes 0.56 s, down from 3.37–3.94 s, and the `r₂` product
stall is gone ([#11687](https://github.com/kim-em/hex-dev/pull/11687)); #11687
does not name the arm, and the baseline is consistent with the clean arm of
the separated-`r₀` diagnostic above.

In that measurement tree `r₂` is censored at the cap, inside
`inversePolynomial` ([Known limits](#known-limits)). Separately, a probe of the
driver over the generic `ℚ(ε)` base found that neither a heartbeat limit
nor cancellation stops it
([#12057](https://github.com/kim-em/hex-dev/issues/12057)).

The tower and nested drivers build the `ℚ(ε)` base with
`Context.infinitesimalRat` (`HexRealClosure/RatBase.lean`). That is
`Context.infinitesimal` typed with `RationalFn.instFieldRat`, so its field
operations use the `RationalFn Rat` operations that #11687 routes through
the `ℤ[x]` gcd. The [paired base comparison](bench-results/real-closure-rat-base/README.md) measures the change against the generic base
on main.

Making the computation interruptible needs polling along the arithmetic call
chain identified in #12057. The paired base comparison does not include the
separated-`r₀` diagnostic.

### Known limits

**Stage `r₂` of the five-stage tower.** The full tower does not finish within
900 s with either base and either storage arm. All four runs of the [paired base comparison](bench-results/real-closure-rat-base/README.md) logged the `r₀` and
`r₁` isolation markers, none logged `r₂`, and all were killed at the cap. The
marker for `r₁` precedes that stage's equation check, so the logs alone place
each kill after `r₁` isolation; the sampled run below is in `r₂`. With the `RationalFn Rat` base, `r₁` isolation
takes 0.21–0.23 s, against 1.16–1.30 s with the generic base.

The BKR fallback at `r₀` cannot be avoided with the current defining
polynomial:
- `r₀`'s defining polynomial factors over `ℚ(ε)` as
  `(X² − 2)((X − ε)² − 2)`. Its roots are `±√2` and `ε ± √2`, so the
  selected least root `−√2` and the root `ε − √2` differ by `ε`.
- No element of `ℚ(ε)` lies strictly between them: such an element would be
  finite with a rational standard part, and its standard part would have to
  be `−√2` ([above](#infinitesimally-close-roots)).
- Every descriptor interval with `ℚ(ε)` endpoints that contains the selected
  root therefore also contains `ε − √2`, however far it is bisected, so it
  holds at least two roots.
  `Frontier.refine?` (`HexRealClosure/BisectionFrontier.lean:559`) bounds
  bisection at `2·(deg + 1)` nodes, and no budget would separate the two.
- The recorded interval `(−91/64, −45/32)` contains exactly these two roots,
  so the cached `rootCount`, which maps `Sturm.countPrepared` over the
  prepared handle (`HexRealClosure/Algebraic.lean:56`), is `some 2`.
  `Context.intervalSign?` (`Algebraic.lean:324`) needs count one for
  opposite endpoint signs, and `Context.singleSign?` (`Algebraic.lean:344`)
  needs `rootCount = some 1`. So `Context.signPoly` (`Algebraic.lean:357`)
  sends every `r₀` query that is still nonconstant after `Context.queryPoly`,
  and is not decided by a linear query's endpoint signs, to
  `Context.signQuery`, the BKR sign determination.

The [sampled attribution](bench-results/real-closure-rat-base/attribution/README.md) of a 300 s run of the `RationalFn Rat` clean arm puts every
sample with Hex frames in Yun's gcd over the `r₁` field for the `r₂` head,
and 124 of 129 in a BKR `signQuery`. In 85 of those 124 the stack has two
nested `signPoly` frames and the query belongs to the inner one: an `r₀`
query issued by `r₁` arithmetic. `ZPoly.ratGcd` appears in 64 samples, 61 of them inside a
`signQuery`; Brown's modular loop is active in 56 samples, 54 of them
inside a `signQuery`. Inclusive samples do not
separate gcd time from the rest of the BKR work, and no query counts or sizes
were recorded, so the samples do not apportion the `r₂` cost further.

Yun's square-free decomposition keeps the reducible square-free head whole.
The selected root's minimal polynomial over `ℚ(ε)` is the factor `X² − 2`,
which has one root near `−√2`; defining `r₀` by it would give a count-one
interval. Every reduced query would then be constant or linear
(`Context.queryPoly_degree`, `HexRealClosure/Algebraic.lean:282`). A linear
query is decided by `Context.intervalSign?` (`Algebraic.lean:324`) from its
endpoint signs or `Context.rootSide`, and one it leaves undecided goes to
the count-one Sturm query `Context.singleSign?` (`Algebraic.lean:344`), so
no query would reach the BKR fallback. Splitting such a head over the
coefficient field is a possible library improvement of unknown cost,
recorded in [#12248](https://github.com/kim-em/hex-dev/issues/12248). The
Phase-4 tower keeps the archived defining polynomial.

Deep tower isolation is reported through `r₁`. With the generic base `r₀`
takes 0.052 s and `r₁` 1.01–1.03 s
([1800 s run](#five-stage-tower-to-an-1800-s-cap)); with the
`RationalFn Rat` base `r₁` takes 0.21–0.23 s. `r₂` is censored at 1800 s in
both storage arms with the generic base, and at 900 s in all four arms of
the paired base comparison. No completion time for `r₂` is predicted. That
time, and the cause of the increase in mean BKR time per call between the
archived `r₁` and `r₂` counter windows, are open questions tracked by
[#12248](https://github.com/kim-em/hex-dev/issues/12248).

Within the `rcf` family, `HexRealClosure` is imported only by
`HexRealCoefficients`, whose goals have closed real coefficient constants.
A syntactic count over the [usefulness corpus](rcf-usefulness.md)
(`reports/data/rcf-usefulness/corpus.jsonl`, 505 goals) finds no goal with
more than three explicit nonrational constant sources. The largest sets are
`√2` and `√3` with `√6` or `√10`, and `π` with `√2` and `√3`. Square roots of
variable expressions are atoms, not constants. The count is of written
sources; the frontend can also collect composite closed expressions as
coordinates, which the count does not bound.

**Five slower rows of the single selected-sign replay.** In the paired run of
[§Single selected-sign replay](#single-selected-sign-replay) (before
`3d7f371bf`, after `d86cc291b`; six rounds alternating `AB`/`BA` on one
leased CPU, host load 44–286), every pair is above 1 in five rows:
`realcount4` `child` (1.033), `nondyadic8` `complete` (1.021), `algebraic1`
`child` and `complete` (1.039, 1.032) and `depth3` `child` (1.052). Their
cause was not isolated. The only change to the timed producer between the
arms is `Descriptor.buildSigns` and `QueryHandle.buildSigns` calling
`Descriptor.buildSignsFrom`, which removes the second `Replay.check` of a
selected-sign build (`HexSignDet/SelectedSigns.lean`,
`HexSignDet/QueryHandle.lean`); the other Lean change adds
`Descriptor.buildSignsFrom` to the producer list of the conformance kernel
check (`conformance/HexRCF/SelectedRoot/KernelCheck.lean`), which the timed
executable does not contain. A later counter diagnostic at a different
source, `3cbf3c06` (`selected-builds/`), records no selected-sign build in
`complete` on `nondyadic8`, `algebraic1` or `depth3` and 4 on `realcount4`;
it is not either measured executable and does not separate `child`. The
measured executables are not retained, and these rows were neither profiled
nor rerun. Layout or host effects are plausible but unproven. A later capture
at current source in which these rows persist or grow is a new finding. These
rows are a known limit by project decision, not by measured evidence.

## Measurement coverage and remaining work

Each row gives the retained coverage and its disposition under
[PLAN/Phase4.md](../PLAN/Phase4.md#exit-criteria); the
[exit-criteria map](#phase-4-exit-criteria) below collects them.

The original [Rioboo](real-closure-rioboo.md) and
[Strzeboński](real-closure-strz.md) inputs have compiled native conformance
drivers and independent exact Z3 checks. They verify 15 computed values and
seven ordered real roots, respectively. These functional checks supply no
scientific timing comparison, operation-count study or whole-tower ablation.

| Required evidence | Retained coverage | Remaining scope |
| --- | --- | --- |
| Exact archived tower workloads | MetiTarski degree-15 input and cubic second stage checked natively and by an independent FLINT oracle; native and Z3 conformance for the two Rioboo scripts and real Strzeboński cases 2/3/4/6; [original CADE-24 source inventory](bench-results/real-closure-cade24-inputs/README.md), including `basic.py`, `nlsat.py` and the executed `tower8` coefficients | The SPEC names the workloads to reproduce: "the family's `basic.py`, degree-15 MetiTarski and `y³+x³+1` cases from `nlsat.py`, `tower8.py`, and Rioboo/Strzeboński workloads" ([SPEC](../HexRealClosure/SPEC/hex-real-closure.md#conformance-and-phase-4-evidence)). `basic.py` is reproduced by [#10778](https://github.com/kim-em/hex-dev/pull/10778) for its supported operations; its two `π` operations (the cubic and the comparison involving `π`) are explicit unsupported records, since they need a caller's `π` provider ([basic examples](hex-real-closure/basic-examples.md)). The MetiTarski degree-15 and `y³+x³+1` stages have native functional checks against the committed fixture and an independent FLINT oracle; the Rioboo scripts and the real Strzeboński cases have native and exact Z3 conformance. `tower8` needs `π` and `e` algebraically independent and is recorded as unsupported, as the SPEC requires; the derived five-stage tower is reported under [Known limits](#known-limits). `ex1.py`–`ex7.py` are not named by the SPEC. Counters are dispositioned in the operation/query row |
| Fixed trial-major scaling | Six trials at four odd degrees in one fixed MetiTarski coefficient field: the retained `n³` capture and the [representative-observation capture](bench-results/real-closure-metitarski-dispatch/README.md) with its source operation bound, ordinary signal floor and attribution | The SPEC's specified workloads are the reproductions quoted in the first row, "deep tower isolation and an adjacent clean-versus-eager normalization ablation", "trivial-path delegation against the existing real-algebraic backend" and "the midpoint/dyadic versus infinitesimal sample alternatives" ([SPEC](../HexRealClosure/SPEC/hex-real-closure.md#conformance-and-phase-4-evidence)). Each has its row in this table; the SPEC names no further input or depth family for scaling |
| Matched clean/eager storage | 48 single-level arms and 96 depth-one/two product/division arms; [fixed `compare` groups](bench-results/real-closure-compare/README.md) at depths 1 and 2: matching hashes of the representation-independent normal form and sign, with direct equality of the unhashed encodings checked at build time at depth 1 | The SPEC's ablation, "an adjacent clean-versus-eager normalization ablation with identical inputs and semantic outcomes", is met by these arms, the [nested measurements](#nested-cleaneager-measurements) and the clean/eager `compare` group. An irreducibility fast path is optional in [#10378](https://github.com/kim-em/hex-dev/issues/10378) ("An irreducibility optimization needs a checked irreducibility proof and is optional"); smaller defining heads after splitting are [#12248](https://github.com/kim-em/hex-dev/issues/12248). Repeated nested zero-test costs are descriptive observations, with no scaling claim |
| Coefficient and evidence growth | Stored degrees, bytes and coefficient bits; selected/query graph bytes in those families; [Phase-4 tower tables](#phase-4-tower-tables): per-descriptor bytes, graph nodes/edges, coefficient counts/bytes, BKR system sizes, denominator bits and counts across the five tower-table families | The SPEC's "Measure bytes, nodes, arithmetic and operand sizes" is covered by graph bytes, DAG nodes and edges, BKR system rows, denominator bits and largest counts, stored coefficient counts and bytes, the arithmetic counters, and the [integer operand sizes](#integer-operand-sizes) of the wrapped GMP arithmetic and comparison calls in each counted computation, including their word operands. Natural numbers below `2^63` and integers from `−2^31` to `2^31 − 1` are unboxed scalars, mostly computed without GMP, so the maxima are exact over the wrapped calls and lower bounds overall. The operand record covers the whole complete-roots computation and does not separate certificate arithmetic from the rest |
| Operation/query counters | Nested callback and selected polynomial/integer gcd diagnostics; [Phase-4 tower tables](#phase-4-tower-tables): 31 generated-C entry counters over 19 cases, the whole-line route of `distinct10` and two driver exercises, with identical ordinary/instrumented records and every kind counting in the runs named to exercise it, covering inversions and gcd splits, gcd/extended gcd, bound searches, bisections, Sturm preparations, uncached Tarski certificates, moment-cache misses, count queries, BKR enumerations/nodes/solves, matrix inverses, Thom comparisons, element equality entries, child adjoins and algebraic sign polynomials | Individual bound attempts are not counted. `Bounds.find?_eq` (`HexRealClosure/Bounds.lean`) tries the dyadic exponents `1, …, 2(n+1)` in order and then the coefficient-height candidate, so any search makes at most `2n+3` attempts, linear in `n` as the SPEC states. The returned bound does not determine the attempt count: the height candidate can itself be a power of two (for `X − 62` the four dyadic candidates fail and the height candidate `64` is accepted on attempt five). Coefficient-sign calls at algebraic levels are counted (`algebraic_sign_poly`, `algebraic_sign_reads` and `algebraic_zero_tests` in `counts7/manifest.json`); rational base signs are inline `Sturm.orderSign` comparisons with no entry. Splits and transports are dispositioned in the outer-isolation row |
| Outer isolation scaling | Functional isolation/policy checks; [Phase-4 tower tables](#phase-4-tower-tables): one bound search per factor, bisected cells never above `2*(deg+1)` (the cap is reached at degrees 4–8), and, with the [coefficient-height bound](#coefficient-height-root-bound), bounded bisection at degrees 10 and 12 followed by one BKR enumeration of the remaining cell; the whole-line route of `distinct10` is counted separately | The SPEC asks to record "splits/transports". Per path: (1) Tower splitting, enlargement and live-context transport are recorded as zero by construction. The tower-table driver (`bench/HexRealClosure/Tables.lean`) imports `HexRealClosure.TowerRoots`, `Trivial`, `RootPolicy`, `TowerRootPolicy`, `RootFrame`, `HexRealAlgebraic.Roots` and `HexSignDet.Codec.Coefficients`, and none of `HexRealClosure.TowerSplit`, `TowerEnlarge`, `TowerEnlargement`, `LiveContext` or `LiveTransport` is in their import closure. (2) Inversion splits by a nonconstant gcd with the defining polynomial (`Element.inverseFactors`) are counted: zero in all 19 cases, one in the `split` exercise. (3) At a cut through a coefficient root, `Frontier.advance?` transports the pending cells on both sides to the quotient head (`Mode.rebind`, `HexRealClosure/BisectionFrontier.lean`); these cuts are inside the counted cell bisections, which do not separate root cuts from regular cuts, and the transported cells are not counted. (4) Same-context root comparison, `Isolation.Root.compare`, is compiled in. Its point, root–point, linear-head and interval routes are not counted, its root–point route can make a selected-sign build (`selected_sign_builds`), and full Thom comparisons are counted. Its common-product comparison (`Descriptor.buildComparison`) and re-encoding (`Descriptor.buildReencoding`) have zero entries in all 19 cases of the [`counts7` capture](#operation-counters), and 2 and 4 in the `comparison` exercise. |
| Root/generator reuse | [Reuse report](real-closure-root-reuse.md): two-trial reuse/order diagnostics from recorded modified worktrees | Descriptive observations with no performance claim |
| Certificate sharing and depth | Functional DAG reading/checking; [Phase-4 tower tables](#phase-4-tower-tables): nodes = tree occurrences within each certificate, so sharing is across descriptors (one distinct graph for all 10–16 `distinct` descriptors); forward-reference and root-cycle mutations rejected by the in-order memo validation (combined encode/mutate/replay times retained); depth 1–3 signature literals satisfy `Sℓ = Sℓ₋₁ + Sℓ,local + 3` | The replay-time and producer recurrences with `bℓ = 1` are [measured at depths 1–3](#certificate-sizes-and-sharing). Levels needing `bℓ > 1` child certificates are not exercised: the SPEC asks for that recurrence only "if a level needs `bℓ` child certificates", and each depth here appends exactly one level entry to its parent's signature. Rejection of forward references and cycles before expansion is the SPEC's functional requirement and is checked; the SPEC asks for no separate prefix-rejection timing |
| Separated compiled stage costs | [Six-round compiled fixed-stage capture](bench-results/real-closure-stage-costs/README.md) reports inclusive zero/Yun, factor assembly, rational complete roots and native complete roots on the same repeated-factor input; [Phase-4 tower tables](#phase-4-tower-tables): 780 runs of 13 directly measured stages over 10 cases (Yun, isolation, preparation, queries, BKR solving, tree and DAG replay, mutation rejection, serialization, child construction, coefficient signs) and fresh-process `rational_root%` elaboration/type-checking totals at degrees 2–16 | Isolated time of the macro's explicit kernel checks. Kernel replay over algebraic tower contexts belongs to the deferred automatic kernel-proof generation contract ([#11889](https://github.com/kim-em/hex-dev/issues/11889)), not to Phase 4 evidence |
| Trivial-path delegation | Native/canonical agreement, `TrivialTests` and independent FLINT conformance; [six-round adjacent complete-root comparison](bench-results/real-closure-trivial/README.md): 72 arms, zero/constant and four repeated-factor degrees, exact root and multiplicity checks; [growing-root comparison](bench-results/real-closure-distinct/README.md): 96 arms, root count = degree, all roots real, 2–8, exact FLINT checks and RSS baseline observations; [paired full-Thom reuse](bench-results/real-closure-thom-order/README.md): 96 before/after arms and untimed encoding applicability; [Phase-4 tower tables](#phase-4-tower-tables): 270 adjacent runs (nine three-arm and nine two-arm cases) over squarefree degree 8 with 0–8 real roots and nonreal roots, nondyadic rational roots, distinct degrees 10/12, algebraic coefficients over `ℚ(√2)` and tower depths 1–3; separate three-arm `distinct10` capture and a censored `distinct12` trivial attempt; [fixed `compare` groups](bench-results/real-closure-compare/README.md) on `(X² − 2)⁴` and `(X² − 2)(X² − 3)`: matching hashes of minimal polynomials, ranks and multiplicities, with direct equality checked at build time on `(X² − 2)²` | Canonical conversion re-enumerates the same squarefree head once per selected root. In the `nondyadic` family trivial/canonical grows with the selected-descriptor count, from 1.22 to 8.36 over 2–8 descriptors, and it is 11.17 at `distinct10`; in the `realcount` family it falls, from 0.398 to 0.102 over 1–4 descriptors. Arbitrary tower contexts beyond depth 3 remain. The censored `distinct12` trivial child gives no timing, and no size is claimed for it. The censored canonical MetiTarski arms (1800 s cap, and the build-bound run during construction of `x³ + 1`) are [functional validation only](bench-results/real-closure-phase4-functional/README.md) of the generic real-algebraic backend, an auxiliary reference with no performance verdict; the native route completes the same workload in 5.47–7.08 s |
| Midpoint/dyadic versus infinitesimal samples | [Six-round adjacent comparison](bench-results/real-closure-samples/README.md): 96 arms, four positive quadratic gaps, identical original sign conditions, exact FLINT/Z3 checks, retained context/value sizes and dyadic cuts; [six-round localSigns comparison](bench-results/real-closure-local-signs/README.md): 48 arms, `Region.localSigns` at the lower boundary took about 6% of the infinitesimal arm's time in every pair, with exact Z3 checks at `sqrt(2)+ε`; [fixed `compare` groups](bench-results/real-closure-compare/README.md) at gap 4: matching hashes of the checked sample sign condition across all four methods | This bounded rational comparison uses library midpoint/infinitesimal producers and a bench-local dyadic search over generic `Root.compare`, without prepared-domain reuse. Its ratios apply to that implementation only; it provides component evidence for [#10301](https://github.com/kim-em/hex-dev/issues/10301); it does not measure all section/ray types, non-Archimedean dyadic gaps or arbitrary tower depth |
| Profiling diagnostics | [Filtered first/second-stage profiles](bench-results/real-closure-metitarski-kernels/README.md) explain observed sorting/sign costs; [eight-root route profiles](bench-results/real-closure-distinct/README.md#diagnostic-attribution) locate generic comparison/conversion and canonical complex-isolation costs | In the first-stage profile the inclusive sample shares are 94.90% for root sorting and comparison (`Isolation.Root.sortBy`, `Root.compare`), 94.31% for `Descriptor.buildComparison` and 94.28% for `Descriptor.buildReencoding`. [#10896](https://github.com/kim-em/hex-dev/pull/10896), merged after the profile, makes `Isolation.Root.compare` use `Descriptor.fullOrder` when both roots have complete Thom encodings of the same stored head ([paired full-Thom reuse](bench-results/real-closure-thom-order/README.md): median ratio 1.109 on the eight-root input). Measured at `e540048f0a`, the [native run](bench-results/real-closure-metitarski-kernels/current-e540048f/README.md) gives the same output as the five-row functional runs and isolates the first stage in 25.3 ms, against 4.94–6.51 s, so the seconds-scale first-stage cost is absent on that invocation. The run exited before its sampler took a stack, so it gives no current attribution of first-stage cost, and it does not attribute the change to any commit. Profile unexpected verdicts, surprising constant factors or unexplained dominant costs outside registered targets |

The accepted filtered profiles supply inclusive Hex attribution with clean
committed postprocessing and recorded stack truncation. The preliminary
whole-process profile and historical gather profiles with missing source
provenance do not supply that filtered contract. Ordinary-kernel correctness,
compiled functional checks and scientific timing have distinct boundaries;
none substitutes for execution of the archived tower8 input or unfinished coverage.
Profiling diagnoses observed costs; it is not a separate phase deliverable.

## Phase-4 exit criteria

`HexRealClosure` takes the compiled track only; it declares no proof-probe
root. Its dependencies are recorded at Phase 4 or later in `libraries.yml`.

| Criterion ([PLAN/Phase4.md](../PLAN/Phase4.md#exit-criteria)) | Evidence |
| --- | --- |
| Every performance claim has a complete scientific run | The one parametric registration, `runMetiSecond` (`bench/HexRealClosure/Bench.lean`), has a complete six-round capture ([MetiTarski dispatch](bench-results/real-closure-metitarski-dispatch/README.md)). The SPEC's linear bound on bound attempts and bisection nodes holds by construction (`Bounds.find?_eq`, `Frontier.refine?`) and in the [operation counters](#operation-counters). The clean/eager ablation, trivial-path delegation and sample comparisons have complete six-round captures (rows above). Deep tower isolation is reported through `r₁`, with `r₂` a [known limit](#known-limits) |
| Representative observations have a complete retained schedule with explicit bounds and limits | The MetiTarski second stage: 24 of 24 attempts completed above the signal floor, with its source operation bound and limitations |
| Each timing finding has an evidence-based disposition | Every row of the coverage table, the [known limits](#known-limits) (including the [five slower rows of the single selected-sign replay](#known-limits), a known limit by project decision whose cause was not isolated), the retained `n³` capture with its corrected declaration, and the censored arms (trivial-path row) |
| Collection follows the shared-host policy | The scientific captures cited for timing claims run on a leased or idle-selected CPU, with adjacent arms in alternating order (or stage order reversed on odd rounds), every completed run retained and no rerun beyond one unchanged rerun, and their manifests record the CPU and load. The exception is the four-round paired comparison of the one-chain Tarski query of [#12025](https://github.com/kim-em/hex-dev/pull/12025) ([§Certificate share and the one-chain Tarski query](#certificate-share-and-the-one-chain-tarski-query)), which alternated AB and BA on one CPU drawn with `shuf`. The standalone diagnostic arms, some on CPUs chosen with `shuf`, are diagnostics with no timing verdict, and the fixed `compare` records, which do not record the CPU or load, are output-agreement checks only |
| Every completed run is retained and linked | Raw exports and manifests under `bench-results/real-closure-*` and `data/real-closure-phase4/`, linked from this report |
| Fixed hash-only registrations carry no performance verdict | The fixed registrations of `hexrealclosure_bench` are correctness and bitrot checks; this report draws no timing verdict from them |
| Every SPEC-named `compare` group reports `allAgreed` | The [fixed `compare` groups](bench-results/real-closure-compare/README.md) for clean/eager storage, trivial delegation and the sample alternatives report `agreement: all functions agree on output` with every expected hash matching |
| `hexrealclosure_bench verify` passes in CI | `hexrealclosure_bench` is in the CI bench-verify pairs (`scripts/ci/lake_targets.py --env`), so the merge-gating `ci.yml` job runs its `list` and `verify`; at this report's commit the same `list` and `verify` pass locally (24 of 24 registrations) |

Work owned by [#10378](https://github.com/kim-em/hex-dev/issues/10378) beyond
Phase 4 remains open there, including producer accounting for levels with
`bℓ > 1`.
