# Exact Mersenne-prime SIMD experiments

The production implementation selects a dedicated transition for p = 2^31−1.
It folds contiguous products exactly and retains Montgomery reduction for
scattered updates. Generic field loops are unchanged. The current measurements
and validation are in “Separate dispatch”; earlier snapshots remain separate.
Archived source blobs, manifests and executable hashes are authoritative. Commit
IDs are supplementary references and need not remain reachable after squash
merges or local worktree cleanup.

The prime is p=2147483647. For canonical factors and coefficients, x=ab<p².
The fold (x AND p)+(x>>31) is congruent to x modulo p and below 2p, so one
conditional subtraction is exact. The existing u32 row ABI supplies 2a mod p;
modular halving recovers a as (m>>1)+(m AND 1)*1073741824. No buffer format,
field bound, output convention or work accounting changes. Other primes retain
the exact Montgomery or narrow Barrett implementation.

## Contiguous and scattered specialization

Snapshot `b3dd413988ad`, commit `a48d7dffa3`, specializes both layouts. The
matched kernel baseline is `7fa53b016617`, commit `ce08647c11`: production
code equals `70aacca874da`, with identical new benchmark registrations in both
arms. Diagnostic and existing fixed cases use the original frozen `70aacca874da`
executable. Kernel preparation is excluded; validation, allocation, elimination,
full decoded output and structural hashing are included. Benchmarks use full-rank
Cauchy matrices with exactly (n³−n)/3 entry updates plus quadratic overhead.
All retained measurements use a leased CPU, one thread and adjacent AB/BA order
on the shared host. Raw metadata records toolchain, ISA, load and binary hashes.
No CI timing is used for scientific claims.

The 96 kernel points on CPU 30 cover 64/128/256/512 with three fixed outer
trials, 4 sec inner target and 32 sec call cap. Every complete output hash agrees.
All eight complexity fits are inconclusive; none is budget-truncated. These are
finite-size observations, not a complexity or overall-fastest claim.

| Matrix size | Contiguous geometric mean B/A | Even-column strided geometric mean B/A |
| ---: | ---: | ---: |
| 64 | 0.9238 | 1.4768 |
| 128 | 0.9503 | 1.3332 |
| 256 | 0.9888 | 1.2989 |
| 512 | 0.9268 | 1.1794 |

The scattered regression prevents selecting this variant for production.
Whole-system timings are variable and do not establish a broad F4 speedup.
Every full basis and every non-timing counter agrees. Exactly one unchanged
repeat is retained; every outlier remains in both runs.

| Diagnostic run | CPU | Candidate geometric mean B/A | Median | Range | Process geometric mean |
| --- | ---: | ---: | ---: | --- | ---: |
| Original | 12 | 0.8923 | 0.9774 | 0.3624–1.4818 | 0.9859 |
| Repeat | 54 | 0.9974 | 1.0053 | 0.5677–1.7608 | 1.0359 |

Pooled 128-process candidate geometric mean is 0.9434, median 0.9877, range 0.3624–1.7608; process geometric mean 1.0106. Existing fixed cases use other primes and retain 240 points, including the 5.9096 cyclic6Small ratio. Per-case means, medians, ranges and all points remain in the analyses.

The 2065-job library/theory/emitter build passes. Its emitters pass 175 matrix, 567 SymPy/Singular basis
and 1288 division oracle cases; fixture bytes are unchanged. Four Clang/GCC
ASan/UBSan variants pass native/portable equality, aliases, malformed prefixes
and budgets. The AVX2 F4 counter window includes 10111 actual Mersenne vectors;
scalar variants include zero. The two new registered benchmarks pass the 32-case
bench verification check in 5 sec. These are correctness checks, not performance
measurements. Full global conformance completion is recorded separately.

Archives contain source blobs for both kernel arms, compiled-driver source,
frozen executable hashes, exact commands, all completed samples and analyses.
SHA-256:

- [mersenne-kernels-b3dd413988ad.tar.gz](raw/mersenne-kernels-b3dd413988ad.tar.gz): `3ea39971ae573e13252edb57ecf3ef6f1946c0cf621cffea3434fdda12f0ff2c`
- [mersenne-production-bench-b3dd413988ad-repeat.tar.gz](raw/mersenne-production-bench-b3dd413988ad-repeat.tar.gz): `693ee187c15c5b0aeb1c82584bb5f9ef2d6114f7d4fa4552bfee44817fa0d9be`
- [mersenne-production-bench-b3dd413988ad.tar.gz](raw/mersenne-production-bench-b3dd413988ad.tar.gz): `a493d4bbff7debc15714ed7a4816248931411c410665a57efc478fbf73d9ba4b`
- [mersenne-production-records-b3dd413988ad-repeat.tar.gz](raw/mersenne-production-records-b3dd413988ad-repeat.tar.gz): `ee4b9cd2c3d86566b599f5bfd54636aa0b7cbc4c8e7f086a2cd4d0a5a87660b7`
- [mersenne-production-records-b3dd413988ad.tar.gz](raw/mersenne-production-records-b3dd413988ad.tar.gz): `f728bfa1863c9c523aefde1cd7eb5e134a19c587f9f45a4cc8a798ddf7733cc5`

## Contiguous-only specialization

`3b7fe1f161ed`, measured commit `30f48e8a77`, uses the exact fold only for
contiguous eight-entry updates. Scattered updates retain Montgomery reduction.
It uses the same matched benchmark baseline `7fa53b016617` and frozen diagnostic
baseline `70aacca874da`. All 96 kernel points on CPU 61 have matching complete
output hashes. All eight fits are inconclusive and none is budget-truncated.

| Matrix size | Contiguous geometric mean B/A | Even-column strided geometric mean B/A |
| ---: | ---: | ---: |
| 64 | 0.9878 | 0.9332 |
| 128 | 1.0058 | 1.0177 |
| 256 | 0.8394 | 1.0043 |
| 512 | 0.9081 | 1.0047 |

The contiguous ratios vary across the two implementation snapshots, especially
at 256 columns. These finite-size observations do not establish a reproducible
size-specific or full-system benefit. Scattered ratios in this snapshot remain
close to baseline. Complete-system results retain substantial variability and
do not establish general F4 leadership. All complete bases
and every non-timing counter agree. One unchanged repeat is retained.

| Diagnostic run | CPU | Candidate geometric mean B/A | Median | Range | Process geometric mean |
| --- | ---: | ---: | ---: | --- | ---: |
| Original | 70 | 0.9608 | 0.9560 | 0.6239–2.4448 | 0.9638 |
| Repeat | 70 | 0.9977 | 0.9866 | 0.7566–1.4749 | 0.9715 |

Pooled 128-process candidate geometric mean is 0.9790, median 0.9815,
range 0.6239–2.4448; process geometric mean 0.9676, median 0.9356,
range 0.5563–2.4741. Fixed cases retain 240 points on CPUs 71/22. Pooled
means are 0.9637 cyclic4, 1.0449 cyclic5, 1.0783 cyclic6, 1.0548 katsura3,
1.1094 reimer5 and 1.3535 cyclic6Small. The fixed regressions, including a
5.5145 ratio, remain in the evidence. No further unchanged repeat is used.

The u8/u16 scan disassemblies contain 1894/1892 instructions respectively in
both frozen executables. After normalizing call target addresses and RIP
displacements, those instruction strings agree. Raw and normalized disassembly
are retained. This comparison is not a semantic proof, does not explain the
fixed timing differences and does not invalidate any completed sample.

The 2077-job library/theory/emitter rebuild, all 175/567/1288 oracle cases,
32-case bench verification and project DAG/phase/manifest/header/line/admission
audits pass. Four Clang and four GCC ASan/UBSan variants pass with 8351 actual
Mersenne vectors inside the AVX2 F4 window and zero for scalar variants. Full
all-project conformance completion is recorded separately. The validation
archive retains the failed concurrent build and successful sequential rebuild.

SHA-256:

- [mersenne-contiguous-kernels-3b7fe1f161ed.tar.gz](raw/mersenne-contiguous-kernels-3b7fe1f161ed.tar.gz): `72cc512a8183f3728c6b976e64adb5ca9680d1364b101c16ce9a2588ddc0431c`
- [mersenne-contiguous-production-bench-3b7fe1f161ed.tar.gz](raw/mersenne-contiguous-production-bench-3b7fe1f161ed.tar.gz): `faa4f31abb04f4967fd2a7460f74e6c3775a9acb82a3c52f2cbe252d734ca0bd`
- [mersenne-contiguous-production-bench-3b7fe1f161ed-repeat.tar.gz](raw/mersenne-contiguous-production-bench-3b7fe1f161ed-repeat.tar.gz): `95b68feea1f86d864ab6eb7215958732e9ec94743129fb22effebef73efcb3a8`
- [mersenne-contiguous-production-records-3b7fe1f161ed.tar.gz](raw/mersenne-contiguous-production-records-3b7fe1f161ed.tar.gz): `6579e3299d7626d1eeaaf3a077beca0b6721d6f7a8fe8c5a6cd5ef2dee0f8263`
- [mersenne-contiguous-production-records-3b7fe1f161ed-repeat.tar.gz](raw/mersenne-contiguous-production-records-3b7fe1f161ed-repeat.tar.gz): `21b27842fc0a78687a3698fe0a721f4323acdb6c64d296dd12191458cf659184`
- [mersenne-contiguous-validation.tar.gz](raw/mersenne-contiguous-validation.tar.gz): `e5800fbe2f688933d6516a2aa6c1b657f8c4671cbceca0a75edfd7da6c641bca`

## Diagnostic results by field

The existing diagnostic observations split by field as follows. Different
implementation snapshots remain separate; no extra timing run is introduced.

| Snapshot | Prime | Paired observations | Candidate geometric mean B/A | Candidate median | Process geometric mean |
| --- | ---: | ---: | ---: | ---: | ---: |
| Two-layout | 32003 | 32 | 0.9562 | 0.9745 | 1.0547 |
| Two-layout | 2147483647 | 32 | 0.9307 | 0.9972 | 0.9683 |
| Contiguous-only | 32003 | 32 | 0.9471 | 0.9490 | 0.9161 |
| Contiguous-only | 2147483647 | 32 | 1.0121 | 1.0023 | 1.0221 |

The original two-layout snapshot also completes the 14036-job full project
conformance build. Its sanitizer counters and completed validation logs are
retained in [mersenne-two-layout-validation.tar.gz](raw/mersenne-two-layout-validation.tar.gz), SHA-256 `46c6f46e13e8aef381feffc1c5582d5d27902b151ceaa709fe41621673d67b69`.

## Separate dispatch

The selected implementation `d1278bde9bd5`, commit `76dfa8e649`, selects a
separate Mersenne transition once per bounded call. The generic u8, u16 and
u32 loops contain no Mersenne branch. Their normalized disassembly matches the
matched baseline: 1894, 1892 and 1912 instructions respectively. Address and
RIP-displacement normalization is retained with the raw disassembly and script;
this is supporting evidence, not a semantic proof.

The baseline is `a93136c7f112`, commit `aeed8d3bdf`. Production code equals
merged `f8c21c8235`. Both arms compile identical shared Cauchy helpers, benchmark
registrations and configuration; their drivers have identical source hashes.
The benchmark fingerprint includes the complete `bench/HexGroebner/` prefix.
All source blobs and both compiled-driver source trees are retained.

The 96-point kernel sweep on CPU 70 has matching complete output hashes. All
eight complexity fits are inconclusive and none is budget-truncated. Ratios
are finite-size observations for this implementation, without pooling earlier
compiled variants or claiming a full-system speedup. Scattered packets use
Montgomery arithmetic in both arms; their ratios contextualize the smaller
contiguous differences and do not establish a distinct benefit at 64 columns.

| Size | Contiguous mean B/A | Median | Range | Strided mean B/A | Median | Range |
| ---: | ---: | ---: | --- | ---: | ---: | --- |
| 64 | 0.9750 | 0.9722 | 0.9606–1.0021 | 0.9909 | 0.9904 | 0.9521–1.0295 |
| 128 | 0.9187 | 0.9194 | 0.9149–0.9207 | 0.9791 | 0.9831 | 0.9428–1.0032 |
| 256 | 0.8687 | 0.8689 | 0.8618–0.8766 | 0.9689 | 0.9653 | 0.9419–1.0003 |
| 512 | 0.8163 | 0.8150 | 0.8102–0.8252 | 0.9685 | 0.9692 | 0.9344–0.9999 |

All 64 diagnostic processes have identical full bases and non-timing counters.
On CPU 33, candidate geometric mean B/A is 0.9981, median 0.9964, range
0.9713–1.0877; process geometric mean is 0.9951, median 0.9970, range
0.9497–1.0183. The field split follows. These samples do not establish a
full-system improvement. No unchanged repeat is used for this snapshot.

| Prime | Pairs | Candidate mean B/A | Median | Range | Process mean B/A |
| ---: | ---: | ---: | ---: | --- | ---: |
| 32003 | 16 | 1.0009 | 0.9974 | 0.9713–1.0877 | 0.9937 |
| 2147483647 | 16 | 0.9953 | 0.9932 | 0.9827–1.0200 | 0.9965 |

The matched fixed sweep retains all 120 points on CPU 71, with identical full
result hashes. Mean B/A is 0.9831 cyclic4, 0.9887 cyclic5, 0.9908 cyclic6,
0.9882 katsura3, 0.9920 reimer5 and 0.9900 cyclic6Small. Complete medians,
ranges and individual samples remain in the analyses.

The 2079-job library/theory/emitter build, all 30 Groebner conformance modules
in a 216-job build, all 175/567/1288 external oracle cases, 32-case benchmark
verification and project audits pass. Four Clang and four GCC ASan/UBSan
variants pass. Targeted contiguous products compare generic and specialized
paths at factors {0, 1, 2, 2^30−1, 2^30, p−1} and coefficients
{1, 2, 2^30, 2^30+1, p−1}, with an assertion that the fold executed. The F4
counter window includes 8351 actual Mersenne vectors; scalar variants use zero.
The two preceding snapshots also complete their 14036-job global conformance
builds; the validation archive retains those completed logs separately.

SHA-256:

- [mersenne-dispatch-kernels-d1278bde9bd5.tar.gz](raw/mersenne-dispatch-kernels-d1278bde9bd5.tar.gz): `905be4611020f612c492b08db913823438e344f687f69145c90024bf8e2b2dcf`
- [mersenne-dispatch-production-bench-d1278bde9bd5.tar.gz](raw/mersenne-dispatch-production-bench-d1278bde9bd5.tar.gz): `4c8fd6d4bea06b20742caa3ce9ca961ceb1f5d7679a15f4a265d5ee480eb9022`
- [mersenne-dispatch-production-records-d1278bde9bd5.tar.gz](raw/mersenne-dispatch-production-records-d1278bde9bd5.tar.gz): `5c16292b373fe55fd931cbfc5e8803e2206131813e4e6c43cf47cd736dff6742`
- [mersenne-dispatch-validation.tar.gz](raw/mersenne-dispatch-validation.tar.gz): `e42d93a52c8f1be5da04001ddefb60503f1369d3336fe8f9fcecb169e2fd4fc9`

## Coverage and source verification

Final validation snapshot `b1e96ea920dd` separates generic u32 and Mersenne
vector coverage. Both Clang and GCC pass all four sanitizer variants with the
full eight-path mask 255, including contiguous and scattered vectors for each
specialization. The F4 window still records 8351 actual Mersenne folds.
The 2079-job library/theory/emitter rebuild also passes.

The only measured-family source difference from `d1278bde9bd5` is a comment
in `matrix_simd.h` documenting the mode and multiplier convention. Removing
block comments makes those two headers identical. Both rebuilt executables
match the timed executables byte for byte; their hashes and both source
manifests are retained. Timings remain attached to their original source
snapshot and are not relabeled or rerun.

The prior 16 linked archives have verified SHA-256 values. Their 1641 candidate
source blobs and 633 baseline blobs match the Git blob IDs in their manifests.
The supplement includes the final complete source family and verification
script. Earlier records sometimes reference a separately archived baseline;
the final matched dispatch records include both complete source families.

[mersenne-dispatch-coverage-validation.tar.gz](raw/mersenne-dispatch-coverage-validation.tar.gz), SHA-256 `19a37a9ca136fcbed1f61b507337eb895ae565da6a6b2dfa4afd2bb72a4237d7`.
