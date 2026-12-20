# HexGroebner signature-based F4, first slice

Source `882b95e93cca` (`hexgroebner_compute`, binary sha256 `621afc5cec5e…`),
all ceilings at `2^50`, prime `2^31 - 1`, degree reverse lexicographic order.
Raw samples, input files, the measurement scripts and the corpus check are in
[`raw/hexgroebner-signature-882b95e93cca.tar.xz`](raw/hexgroebner-signature-882b95e93cca.tar.xz)
(sha256 `bf4832aa4a79f94248dde79cf1b0eca20be75c4005936e6dcd08518b1d3fce32`).

## Method

Plain F4 (A) and the signature route (B) ran from the same binary as adjacent
arms on one leased CPU (`scripts/bench/cpu_lease.py`, `taskset`), six trials
alternating `AB`/`BA`, every sample retained. Time is the driver's
`candidateNanos`. Default msolve (`-v 2 -g 2 -t 1`, 037477e3) ran six trials on
a leased CPU after the Hex arms; its time is its `overall(elapsed)`, printed to
0.01 s. The msolve calls interleaved with the Hex arms printed their round logs
to stderr, which was not captured, so only their wall times survive in
`ab.jsonl`. All samples were retained. Intervals are 95% t-intervals of the
mean log ratio over trials. Every sample of both Hex routes returned the same
basis (sha256 of the basis compared per sample).

The zero-row share is zero reductions / (zero reductions + new elements). For
plain F4 this is `matrixZeroRows / matrixTargets`. For the signature route it
counts the labelled phase only. For msolve it is the sum of the per-round
`new`/`zero` columns before the final reduction.

Input sha256:

| input | `.json` | `.ms` |
|---|---|---|
| kat11-31 | `9449f100944b…` | `dd6e091cc7b3…` |
| kat12-31 | `2a5bd265dfcd…` | `fce3a20af8d0…` |
| dense-quadratic10-31 | `5996c647d62f…` | `caf30c8a2da8…` |
| cyclic7-31 | `863d5bf67a54…` | `223d901cf774…` |
| eco11-31 | `369cae937e66…` | `8027f2699ee4…` |

## Results

| case | plain zero share | signature zero share | msolve zero share | reductions, plain / signature | peak rows, plain / signature / msolve | rounds, plain / signature / msolve |
|---|---:|---:|---:|---:|---:|---:|
| kat11 | 70.9% (3934/5548) | 29.5% (228/772) | 29.5% (228/772) | 19310575 / 518906 | 12418 / 4365 / 4365 | 13 / 18 / 11 |
| kat12 | 73.6% (8807/11960) | 30.9% (476/1542) | 30.9% (476/1542) | 99777252 / 2028044 | 28554 / 11161 / 11161 | 19 / 21 / 12 |
| dense-quadratic10 | 70.5% (3055/4332) | 42.5% (308/724) | 42.5% (308/724) | 4896034 / 416586 | 4146 / 1108 / 1108 | 10 / 11 / 10 |
| cyclic7 | 59.3% (2024/3414) | 18.2% (188/1033) | 69.7% (2054/2949) * | 479834 / 316054 | 979 / 3648 / 966 | 26 / 38 / 36 |
| eco11 | 67.5% (2829/4192) | 43.7% (747/1710) | 84.6% (2882/3406) * | 6158550 / 1559210 | 10250 / 6274 / 10300 | 19 / 27 / 21 |

\* msolve hands over to plain F4 in an early round on cyclic7 and eco11, and its
counts include the plain phase. The signature route has no handover yet.

| case | plain s (median) | signature s (median) | msolve s (median) | signature / plain [95% CI] | signature / msolve [95% CI] |
|---|---:|---:|---:|---:|---:|
| kat11 | 5.366 | 0.889 | 0.200 | 0.163 [0.159, 0.166] | 4.3 [4.2, 4.4] |
| kat12 | 54.771 | 4.889 | 1.150 | 0.092 [0.084, 0.101] | 4.4 [4.1, 4.7] |
| dense-quadratic10 | 2.504 | 0.545 | 0.150 | 0.218 [0.213, 0.224] | 3.9 [3.6, 4.2] |
| cyclic7 | 0.203 | 0.791 | 0.060 | 3.91 [3.85, 3.98] | 13.1 [11.8, 14.6] |
| eco11 | 1.184 | 1.584 | 0.240 | 1.31 [1.26, 1.36] | 6.6 [6.4, 6.9] |

Where msolve stays in signature mode (kat11, kat12, dense-quadratic10), the
signature route matches it exactly in zero reductions, new elements and peak
matrix rows. The extra rounds come from the default batch cap of 1024
signatures, which splits degree classes that msolve selects whole. The
remaining gap to msolve is constant factor, about 4×. The profile puts it in
pair installation and the syzygy criterion (linear scans), reducer lookup, and
elimination.

## Corpus

`scripts/bench/groebner_signature_check.py` compared complete bases of both
routes on the 126 inputs of `f4-fixed-corpus-v2` plus 13 dev inputs (139 runs,
some duplicate corpus inputs), with a 600 s timeout per run and 32 parallel jobs
(correctness only, not timing):

- 108 inputs passed: equal bases, Singular agreeing where it ran, and the
  expected `ComputeError.route` rejection for characteristic 2 and lex.
- 3 inputs had equal bases but Singular timed out after 120 s
  (kat12-31, dense-quadratic12-15/31).
- 28 inputs were incomplete through timeouts and gave no mismatch:
  - 8 time out in both routes: eco15, kat15 and cyclic10 at both primes, and
    eco14 at both primes.
  - 3 time out only in plain F4: kat14 (the signature route completes it).
  - 17 time out only in the signature route: reimer7/8, KLYZ12/13/22 and
    cyclic9, where plain F4 takes 3–350 s. msolve hands over to plain F4 on
    reimer7 and KLYZ22 as well. These are the inputs for slice 2's handover.

No input produced a mismatch.
