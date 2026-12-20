# Delayed reduction and native metadata-load experiments

The tested exact u64 delayed-reduction and native metadata-load prototypes do
not improve the existing multiplied-row engine consistently. They are not
selected for production. Delayed reduction remains a required optimization
objective; these finite observations do not establish a language limitation.
All completed samples, regressions, failed checks and exact source snapshots
remain available below.

## Contract and validation

The baseline is the frozen multiplied-row engine `c9fcd659ff93` (computational
commit `68086d6576`). Scalar delayed accumulation is `bca52b174b5d`, commit
`48ce93f451`; AVX2 accumulation is `89a5bdc1fd9b`, commit `ef86e98ba4`.
Two-byte fields use eight-byte dense slots and minimal-width sparse residues.
Each update adds an exact nonnegative multiple modulo p, reducing before a
u64 overflow. Pivot tests and sparse extraction reduce exactly. Four-lane
AVX2 handles contiguous and scattered updates, with a scalar fallback that
preserves the precise malformed/overflow prefix. Calls remain bounded by
4096 transitions; state, work, trace and parent-budget distinctions remain.

Portable bodies use exact Nat arithmetic. Native/portable states, projection
against immediate reduction, malformed and aliased buffers, large Nat fields,
near-u64-max accumulators and 5000-column resumed scans agree. Both scalar and
SIMD prototypes pass library/theory/conformance builds and the independent
175 matrix, 567 SymPy/Singular basis and 1288 division/membership oracles.
The SIMD snapshot passes a 14204-job build. Clang/GCC ASan+UBSan variants pass,
with 12475 delayed scan and 12848 delayed gather calls per variant, plus 4973
contiguous and 5121 scattered successful delayed vector calls in vector
variants. Protected-page tests cover both buffer ends, invalid coefficients,
index rejection, exact u64 boundary sums and overflow fallback. Classic paths
and all existing width/vector combinations remain exercised. Failed initial
prototype builds are retained and the recorded final builds pass.

The metadata-load prototype `58b8615b2967`, commit `e3f4e80cd1`, adds a checked
borrowed eight-byte little-endian native read, without alignment assumptions.
Its compiler rewrite is proved in Lean; truncated and arbitrary-precision
indices retain the old fallback. The native implementation itself is checked
against its portable definition. Both compilers' four sanitizer variants pass;
a dynamic F4 counter window ends at 86530 native word loads. A 2065-job
library/theory/bench/emitter build and the same external oracles pass. This
prototype changes no complete basis or operational counter.

## Full-system measurements

Host chungus2, shared AMD EPYC 9455, Lean 4.35.0-rc3, generated C Clang 23.1.0,
FFI Clang 23.1.3. One thread uses an automatically leased CPU. Every experiment
runs adjacent AB then BA. The unchanged 16-system diagnostic suite uses p32003
and 2147483647, ten-second per-process and 16-GiB address-space limits, complete
reduced grevlex output and equality of every full basis. Candidate time includes
canonicalization, F4 and final interreduction; process time additionally includes
startup, parsing and output. Certification and kernel checking are excluded.
The suite is diagnostic, neither balanced nor held out.

| Prototype | CPUs | Processes | Candidate B/A geometric mean | Median | Range | Process geometric mean |
| --- | --- | ---: | ---: | ---: | --- | ---: |
| Scalar delayed | 24/41 | 128 | 1.0071 | 1.0092 | 0.5420–2.1026 | 1.0186 |
| AVX2 delayed | 63 | 64 | 1.0110 | 1.0011 | 0.9241–1.5500 | 0.9595 |
| Native metadata load | 78 | 64 | 0.9961 | 0.9978 | 0.9538–1.0107 | 0.9508 |

Only the scalar experiment uses one unchanged diagnostic rerun after mixed
observations. The other prototypes use no unchanged rerun. Delayed workspace
work/byte counters change; all other counters and complete bases agree.

Registered fixed cases retain five declared repetitions, structural basis hashes
and actual inner-repeat normalization. All points complete and hashes agree.
Only cyclic6Small uses two-byte coefficients; the other fields do not select
this delayed path. Scalar has one unchanged rerun; AVX2 and metadata have none.

| Case | Scalar delayed B/A | AVX2 delayed B/A | Metadata B/A |
| --- | ---: | ---: | ---: |
| cyclic4 | 0.8606 | 0.9925 | 0.9885 |
| cyclic5 | 0.8880 | 1.0601 | 1.0284 |
| cyclic6 | 0.9884 | 1.0044 | 1.0271 |
| katsura3 | 0.9368 | 1.0539 | 1.0204 |
| reimer5 | 1.0522 | 1.0010 | 1.0221 |
| cyclic6Small | 1.0343 | 1.0028 | 1.0288 |

Scalar retains 240 points on its original and repeat CPUs; AVX2 retains 120 on
CPU 62 and metadata 120 on CPU 18. Medians, every individual ratio, CPU affinity,
load observations, failures and ranges remain in the raw analyses. Large
outliers in unaffected cases are retained, not filtered or used as evidence of
an algorithm change. No later rerun is used to select favorable samples.

## Matrix kernels and profile

Both campaigns compare the frozen immediate-reduction baseline with delayed
accumulation at p32003 on Cauchy matrices, contiguous or even-column scattered.
The registered custom ladder is 64/128/256/512 with three trial-major outer
trials, a four-second inner target and 32-second per-call cap. All 96 completed
points per campaign have equal full decoded result hashes. Every export reports
an inconclusive complexity verdict; none is budget-truncated. These are finite
size timing observations, not a complexity claim.

The scalar campaign originally supplied floor/ceiling flags that do not apply
to a custom ladder. The CLI ran the complete declared ladder for both arms.
The original command/metadata and an explicit protocol correction are retained;
no points were discarded. The SIMD campaign requests the actual full ladder.

| Layout/size | Scalar delayed B/A | AVX2 delayed B/A |
| --- | ---: | ---: |
| cauchy16/64 | 1.3533 | 1.1665 |
| cauchy16/128 | 1.5439 | 1.2256 |
| cauchy16/256 | 1.8365 | 1.2168 |
| cauchy16/512 | 2.1037 | 1.2102 |
| cauchy16Strided/64 | 1.2866 | 1.1408 |
| cauchy16Strided/128 | 1.3567 | 1.1464 |
| cauchy16Strided/256 | 1.3795 | 1.1012 |
| cauchy16Strided/512 | 1.4218 | 1.0748 |

Scalar uses CPU 7; SIMD uses CPU 21. Both remain slower than the existing exact
minimal-width AVX2 kernels on these sizes, despite the SIMD improvement over
scalar delayed arithmetic. Wider dense storage and four rather than eight
vector lanes are implementation tradeoffs; the timings alone do not isolate
their causal costs.

To explain the lack of a full-system benefit, two sequential two-second,
one-repetition perf captures profile cyclic6Small, CPU 44, 1999 Hz with DWARF
stacks. Neither loses samples. Baseline/native scan self samples are 3.41% and
3.60%; monomial combine is 6.93% and 6.74%, reference-count decrement 8.47% and
8.25%, allocation 5.68% and 5.18%, free 5.44% and 5.35%. Baseline and delayed
observe 16.886ms and 17.189ms per inner operation under perf; this sequential
profile is not an adjacent timing comparison. Restricted kernel symbols stay
unresolved. The samples point toward monomial/storage overhead as further work;
no costs are attributed to hypothetical compiler limitations.

## Retained evidence

Source manifests/blobs, frozen binary hashes, exact commands, complete raw
outputs, analyzers and validation logs are archived. Reconstruct `root-sources`
over the declared baseline and rebuild the archived driver; fixed cases use
`hexgroebner_bench`. Source identities are independent of invoking-checkout
commit/dirty fields in benchmark exports. SHA-256:

- [delayed-kernels-bca52b174b5d.tar.gz](raw/delayed-kernels-bca52b174b5d.tar.gz): `f786a847605fbaabed944715cb385716b0238909e897a21950ee615384105265`
- [delayed-production-bench-bca52b174b5d.tar.gz](raw/delayed-production-bench-bca52b174b5d.tar.gz): `d66dc16c10126962b9e1617bae3ab9408797b890e459aaef7060de2046d2fb31`
- [delayed-production-bench-bca52b174b5d-repeat.tar.gz](raw/delayed-production-bench-bca52b174b5d-repeat.tar.gz): `e9cb273617a068c7239c9e278c606c11c016bdf843701817e2a2180a4955f62f`
- [delayed-production-records-bca52b174b5d.tar.gz](raw/delayed-production-records-bca52b174b5d.tar.gz): `82d1ddae83f14d9ecd66d263eb9c86131f1816abe0a981fc7edf7017a65b582f`
- [delayed-production-records-bca52b174b5d-repeat.tar.gz](raw/delayed-production-records-bca52b174b5d-repeat.tar.gz): `593b8b2c9539652f04bf874955f2c6d2ab56b588b982be6a576d290b409d6cde`
- [delayed-scalar-validation.tar.gz](raw/delayed-scalar-validation.tar.gz): `5db34a61a25ed813ec4131b4c6a4354e0c9c95fd758935a275df933129d627c6`
- [delayed-simd-kernels-89a5bdc1fd9b.tar.gz](raw/delayed-simd-kernels-89a5bdc1fd9b.tar.gz): `9b2d5f58a6d20c1872932328a09442052e83294e1000a9c70167d9b30c55bb3e`
- [delayed-simd-production-bench-89a5bdc1fd9b.tar.gz](raw/delayed-simd-production-bench-89a5bdc1fd9b.tar.gz): `733c7efb5bb4ff7cb1e048283d6569e51cd30f471d3addd3305baa813ba05c13`
- [delayed-simd-production-records-89a5bdc1fd9b.tar.gz](raw/delayed-simd-production-records-89a5bdc1fd9b.tar.gz): `92f0ec2801781afb0d2a28e91daf7bf384e842886ceef4dd2c272ec5c386553b`
- [delayed-simd-validation.tar.gz](raw/delayed-simd-validation.tar.gz): `8614552a7e1ae63db25738e8c26b78b4ba2be009a4492aa723160d86f9e28d5f`
- [delayed-simd-profile.tar.gz](raw/delayed-simd-profile.tar.gz): `0c375673252321fd24253ce3296a24c8866151b9b9df2f78557fbd1fa1a24428`
- [word-production-bench-58b8615b2967.tar.gz](raw/word-production-bench-58b8615b2967.tar.gz): `bdc25562bff305796d1e7998ca20c88786806a78e676b7c6b7ae575eb4f41bcb`
- [word-production-records-58b8615b2967.tar.gz](raw/word-production-records-58b8615b2967.tar.gz): `d09bf634a7934a445ca9a79199520777cc51d984a7e7b9720e677d164e824a51`
- [word-production-validation.tar.gz](raw/word-production-validation.tar.gz): `c3e6168da067f2d0702cdd0c633f2d0ec397ae624695a6c41d580f762a6a0f90`

## Eight-lane delayed accumulators

The u32 per-lane snapshot `195f7f005fde` (production commit `8ab94ef992`)
keeps exact unreduced sums until the next addition would overflow. The baseline
is the final owned-set multiplied-row snapshot `70aacca874da`. Default routing
uses this representation only for two-byte prime fields; other fields retain
the baseline. It consumes four bytes per dense coordinate and preserves exact
prefix rejection, work limits and independent certification. This snapshot is
an experiment and is not selected for production.

All 64 diagnostic processes complete with identical full bases and non-resource
counters. Candidate geometric mean B/A is 1.0476, median 1.0678,
range 0.6014–1.5702 on CPU 89. Process geometric mean is 1.2833,
median 1.2132, range 0.5050–5.0311. The 120 fixed points on CPU 34 retain
all variability: geometric means are 0.9574 cyclic4, 1.3036 cyclic5,
0.9232 cyclic6, 1.1127 katsura3, 0.9321 reimer5 and 1.1550 cyclic6Small.
No unchanged repeat is used for this snapshot.

The full declared Cauchy ladder 64/128/256/512, three outer trials and adjacent
AB/BA schedule retain 96 points on CPU 70. Every complete output hash agrees.
Contiguous geometric mean B/A at those sizes is 1.1022/1.4214/1.6695/1.9142;
even-column strided is 1.0062/1.2993/1.5021/1.6434. All eight complexity fits
are inconclusive and none is budget-truncated. These finite-size regressions
do not support adoption. Raw source blobs, binary hashes, samples, analyses and
protocol corrections are retained. Inherited arm prose was corrected separately;
the recorded actual commands and binary/source hashes were already correct.

- [delayed32-kernels-195f7f005fde.tar.gz](raw/delayed32-kernels-195f7f005fde.tar.gz), SHA-256 `73390468ecf8d6c401f077ac383388f8733867bbc51640b45e1cb8f75b9deac7`.
- [delayed32-production-bench-195f7f005fde.tar.gz](raw/delayed32-production-bench-195f7f005fde.tar.gz), SHA-256 `2d68ae44ff85b03b90824e14aa8213452f381fd2331abb32f208309f6c754f74`.
- [delayed32-production-records-195f7f005fde.tar.gz](raw/delayed32-production-records-195f7f005fde.tar.gz), SHA-256 `291ea242f01eb91787c0374ec3fcb27b6519e9abec41b242ecd811af7fe24169`.

## Eco10 profiles

[Raw Eco10 profiles](raw/pair-rows-eco-profile.tar.gz), SHA-256
`63059c7b4059a9a16ff42d5f47bb66aed0b0607f455a22bb6287ef4ec0496309`,
use frozen engine `70aacca874da` on leased CPU 55. The archive records exact
inputs and binary hashes, load context, all eight process outputs per field,
1999 Hz DWARF recordings and reports. There are no lost samples. All eight full
bases agree within each field. Startup, parsing and output are included; these
are explanatory profiles, not matched timing comparisons.

The u16 scan accounts for 19.84% of self samples at p32003; the u32 scan
accounts for 25.69% at p2147483647. Allocation/deallocation, monomial operations,
reducer construction and symbolic preprocessing account for additional costs.
The profiles motivate arithmetic experiments but do not establish a language
limitation or assign causal costs to individual source operations.

## Block normalization experiment

`160542b663af`, commit `905e7de471`, normalizes all eight u32 lanes when any
lane would overflow. This reduces per-lane selection overhead and preserves the
portable model exactly, including non-overflowing lanes normalized by a neighbor.
A kernel `decide` example checks this block behavior at p257. Native vectors and
scalar fallback implement the same policy, including malformed-prefix replay.

All 64 diagnostic processes match complete bases and non-resource counters.
On CPU 91, candidate geometric mean B/A is 1.0684, median 1.0206,
range 0.5629–2.2105; process geometric mean 1.0228, median 1.0707,
range 0.3084–2.6984. All 120 fixed points on CPU 24 have matching full hashes:
means1.1958 cyclic4, 1.0261 cyclic5, 1.4761 cyclic6, 1.3190 katsura3,
0.8685 reimer5 and 1.0066 cyclic6Small. Every observation remains.

The 96-point kernel sweep on CPU 35 has matching full output hashes, all fits
inconclusive and none budget-truncated. At64/128/256/512, contiguous geometric
means B/A are 1.1522/1.2054/1.2187/1.1889; strided are
1.2093/1.2973/1.2520/1.3221. This snapshot also remains an experiment.
No unchanged repeat is used. No compiler/runtime impossibility follows.

The final2070-job targeted build, 14042-job full conformance build and all
175/567/1288 external oracle cases pass. Four Clang and four GCC sanitizer
variants pass. The AVX2 window counts11836 delayed scans, 11776 gathers,
1469 contiguous vectors and 2258 scattered vectors; scalar variants use zero
vectors. Validation includes guard pages, all residue boundaries, exact
UInt32 overflow repair, aliases, invalid prefixes, resumed 5000-column scans,
shared derivations and complete cyclic5 F4 comparison.

SHA-256:

- [delayed32-block-kernels-160542b663af.tar.gz](raw/delayed32-block-kernels-160542b663af.tar.gz): `517f43b71fdf52cf38a37f310f99005e6e59ed4b1e144dce556bac8f7696ab08`
- [delayed32-block-production-bench-160542b663af.tar.gz](raw/delayed32-block-production-bench-160542b663af.tar.gz): `e61deba703f586d0d9270a6730f0d99b3ab9291da78934e452daf0297b23f9b1`
- [delayed32-block-production-records-160542b663af.tar.gz](raw/delayed32-block-production-records-160542b663af.tar.gz): `e2e3fc3c44fb3edece4ad9ab2e86c0d90d869bfa465997d05a46962cef2fc560`
- [delayed32-validation.tar.gz](raw/delayed32-validation.tar.gz): `4751b4d45ad1627d224254e047968bad657ebf049da894795e5572c8ed7ba557`

## Accumulators bounded by the square of a wide modulus

The `323c2f030879` experiment stores each dense value in `[0,p²)` in a
little-endian u64 slot. Subtracting the canonical product `factor*b` and adding
`p²` on underflow preserves that bound and the represented residue. Since
`p < 2^31`, the product and bound are below `2^62`. Reduction modulo p occurs
at column tests and output. Sparse coefficients retain four-byte storage.
Only four-byte fields use this route. Four-lane exact AVX2 updates cover both
contiguous and scattered destinations; bounded transitions retain 4096 logical
ticks and portable error/work prefixes. No other engine's source is copied.

The pure model proves its correction bound and integer balance. Clang and GCC
pass all four ASan/UBSan variants. Guard-page tests cover both buffer ends,
strides 1–8, exact equality, underflow, maximal valid accumulators, zero/maximal
factors and invalid residues/indices without partial writes. Compiled counters
record 12410 delayed scans and 12543 gathers at the end of the F4 window, and
15382 contiguous/10978 scattered vector packets; scalar variants record zero
packets. The 1955-job relevant conformance/theory build and independent
175 matrix, 567 basis and 1288 division checks pass. Only the three F4 work
counters change in refreshed fixtures; every input, basis and other counter is
identical. The validation archive retains the earlier fixture-drift failure and
the earlier canonical-Mersenne F4 coverage assertion: delayed F4 uses a different
kernel. Canonical Mersenne primitives remain covered separately by mask 255.

The measured source commit is `19d08c4f7f7e2896db43511aca8a198864a36ae3`;
subsequent carrier-registration and fixture-only changes preserve the source
family. The baseline is dedicated Mersenne dispatch `b1e96ea920dd`. Both arms
use identical benchmark sources. All campaigns use one automatically leased
CPU per sweep, adjacent AB then BA and retained completed samples. No unchanged
repeat is used, and the two distinct field suites are not pooled.

The original 16-input development suite retains 64 successful processes and
32 complete-basis agreements on CPU 13. Candidate geometric mean B/A is 1.0063,
median 1.0037 and range 0.9737–1.0691. Process geometric mean is 0.9743.
Candidate ratios separated by field are 0.9999 at 32003 and 1.0128 at
2147483647. Candidate timing includes canonicalization, F4 and final reduction;
process timing additionally includes startup, parsing and complete output.
Certificate generation, independent final certification and kernel checking
are excluded from both timing claims.

The companion wide-field suite lifts the same eight p31 systems through signed
integer coefficients into 65537 and 2147483629. Its generator, exact inputs,
separate suite hash and runner are retained. On CPU 61, all 64 processes succeed
and all 32 complete bases agree. Candidate B/A is 1.0269, median 1.0207 and
range 0.9695–1.2771; process B/A is 1.0212. Field-specific candidate ratios
are 1.0366 at 65537 and 1.0173 at 2147483629. These are additional development
inputs, with no held-out or leadership claim.

All 120 registered fixed points complete on CPU 16 with equal structural basis
hashes and five declared repetitions. The case geometric means are cyclic4
1.0152, cyclic5 1.0120, cyclic6 1.0014, Katsura3 1.0068, Reimer5 1.0257 and
cyclic6Small 1.0031. Individual ratios, medians and ranges remain in the archive.

The complete 64/128/256/512 Cauchy kernel ladders retain 96 points on CPU 14,
three outer trials, four-second inner targets and 32-second call caps. All
complete output hashes agree. All eight fit verdicts are inconclusive; none is
budget-truncated. The following are finite-size observations, not fitted
complexity claims.

| Columns | Contiguous B/A | Strided B/A |
| --- | ---: | ---: |
| 64 | 1.1612 | 1.0997 |
| 128 | 1.2667 | 1.1225 |
| 256 | 1.2954 | 1.0646 |
| 512 | 1.3082 | 1.0092 |

The full-system and kernel evidence does not justify production selection.
The source, both source manifests and blobs, binary identities, inputs, all
samples, failures, compiler flags and validation records are retained:

- [square-delayed-kernels-323c2f030879.tar.gz](raw/square-delayed-kernels-323c2f030879.tar.gz): `1eca24553513629b5162aff12ae3b7cc68dc2266e9b58694e59ea560b6401a01`
- [square-delayed-production-bench-323c2f030879.tar.gz](raw/square-delayed-production-bench-323c2f030879.tar.gz): `3df56d4814d708f52e477ef307b089784de53e34404c421a35bd4e8956a80f3f`
- [square-delayed-production-records-323c2f030879.tar.gz](raw/square-delayed-production-records-323c2f030879.tar.gz): `74b0ef8dd62cacca03c691b3d9cef6ca949c7168c4827f30188efbd2b28f57c5`
- [square-delayed-validation.tar.gz](raw/square-delayed-validation.tar.gz): `94f82fe56201db8931ffd2e0de29473d75ecf1028544534ffb63b807c8e5aee3`
- [square-wide-production-records-323c2f030879.tar.gz](raw/square-wide-production-records-323c2f030879.tar.gz): `5873409187d2a5316cca4f4a94632c6a320fa9c6b0b26c2da7b478efbe0fb398`
