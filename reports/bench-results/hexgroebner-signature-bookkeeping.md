# HexGroebner signature-based F4, per-round bookkeeping and large frames

The final slice 4 driver (sha256 `965636e4c73e…`) against this branch and
default msolve 0.11.0 (`-v 2 -g 2 -t 1`, binary sha256 `b7805574861c…`). All
Hex ceilings at `2^50`, degree reverse lexicographic order. Raw samples, the
measurement scripts, round traces, profiles and the generated inputs are in
[`raw/hexgroebner-signature-bookkeeping.tar.xz`](raw/hexgroebner-signature-bookkeeping.tar.xz)
(sha256 `44fb7d7b16fd175779e03941ddb19a299020c6cca887b95dcda58c9d16037c9f`).
kat11, kat12, dense-quadratic10, cyclic7 and eco11 are the inputs of the
[first-slice measurements](hexgroebner-signature.md). noon7 (prime `2^31 - 1`)
and minrank `d=2, p=2, q=7, r=2` (prime 32003) come from the comparator corpus;
noon7's coefficients are lifted from its GF(32003) copy. cyclic10 over GF(2)
and eco14 over GF(32003) and GF(2^31 - 1) are the three inputs of the cactus
plot that default msolve solves and Hex did not.

## Method

Slice 4 (A), this branch (B) and msolve (M) ran as adjacent arms on one leased
CPU (`scripts/bench/cpu_lease.py`, `taskset`), ten trials alternating the
orders `ABM` and `MBA`. Every sample is retained. Intervals are 95%
t-intervals of the mean log ratio over trials. Every Hex sample of a case
returned the same basis. Hex time is `candidateNanos` (`resumeBasis` and
`decodeCandidate`) and `basisNanos` (`resumeBasis` alone); msolve time is its
`overall(elapsed)`, printed to 0.01 s, which makes the noon7 and minrank
msolve ratios coarse. Cases prefixed `f4:` use the plain F4 route in both Hex
arms; the others use the signature route.

## Results

| case | slice 4 s | this branch s | this branch, basis s | msolve s | this / slice 4 | this / msolve | this / msolve, basis |
|---|---:|---:|---:|---:|---:|---:|---:|
| kat11 | 0.341 | 0.312 | 0.300 | 0.17 | 0.919 [0.904, 0.934] | 1.81 [1.77, 1.84] | 1.74 [1.71, 1.77] |
| kat12 | 1.558 | 1.514 | 1.470 | 0.96 | 0.971 [0.955, 0.988] | 1.58 [1.56, 1.61] | 1.54 [1.51, 1.57] |
| dense-quadratic10 | 0.201 | 0.196 | 0.185 | 0.13 | 0.973 [0.964, 0.982] | 1.52 [1.49, 1.54] | 1.43 [1.41, 1.45] |
| noon7 | 0.613 | 0.150 | 0.147 | 0.03 | 0.246 [0.242, 0.251] | 4.73 [4.26, 5.25] | 4.63 [4.17, 5.15] |
| cyclic7 | 0.519 | 0.402 | 0.397 | 0.05 | 0.776 [0.762, 0.790] | 7.96 [7.70, 8.23] | 7.87 [7.61, 8.13] |
| eco11 | 0.800 | 0.689 | 0.685 | 0.20 | 0.859 [0.831, 0.889] | 3.46 [3.40, 3.51] | 3.43 [3.38, 3.48] |
| minrank q7 | 0.062 | 0.062 | 0.059 | 0.03 | 0.971 [0.956, 0.987] | 1.89 [1.52, 2.34] | 1.82 [1.47, 2.25] |
| f4: kat11 | 1.330 | 1.342 | 1.326 | 0.17 | 1.001 [0.989, 1.014] | 7.56 [7.22, 7.92] | 7.47 [7.14, 7.83] |
| f4: cyclic7 | 0.132 | 0.132 | 0.129 | 0.05 | 1.015 [0.985, 1.045] | 2.55 [2.48, 2.62] | 2.51 [2.44, 2.58] |
| f4: eco11 | 0.462 | 0.452 | 0.446 | 0.21 | 0.991 [0.963, 1.020] | 2.23 [2.20, 2.26] | 2.19 [2.16, 2.22] |
| f4: noon7 | 0.254 | 0.259 | 0.255 | 0.03 | 1.010 [0.981, 1.040] | 8.43 [8.02, 8.86] | 8.29 [7.89, 8.71] |

Medians in seconds. The goal of at most 1× msolve is not reached on any case.
On noon7 the signature route is now faster than plain F4 (0.150 s against
0.259 s); in slice 4 it was 2.4 times slower.

## Changes

Each change was measured against the one before it, ten trials `AB`/`BA` on
one leased CPU; B/A of the basis time with its 95% interval. All arms of every
run returned the same basis per case.

| change | kat11 | dense-quadratic10 | kat12 | noon7 | cyclic7 | eco11 |
|---|---:|---:|---:|---:|---:|---:|
| reducer signatures interned natively | 0.921 [0.909, 0.934] | 0.961 [0.958, 0.964] | 0.955 [0.944, 0.966] | | | |
| inert rounds skipped | 1.001 [0.996, 1.005] | 1.002 [0.999, 1.005] | 0.998 [0.993, 1.003] | 0.296 [0.294, 0.297] | 0.824 [0.822, 0.827] | 0.961 [0.955, 0.967] |

Two measured changes were not kept: `Array.qsort` for the signature row sort
(1.005, 1.009, 1.005 on kat11, dense-quadratic10, kat12; `ab5-qsort.jsonl`) and
prefetching in batched monomial products (1.018, 1.033, 1.008 in the signature
route, 1.008–1.019 in plain F4; `ab5-pref.jsonl`).

**Native reducer signatures.** Symbolic preprocessing computes each reducer's
signature `monomial / lm(d) · sig(d)` with the arena's native quotient and
product and compares interned monomials, instead of building an exponent
vector in Lean and comparing it. A dropped reducer's signature is therefore
interned. One whose exponents or degree the arena cannot represent is compared
by exponent values, so no input that completed before now fails.

**Inert rounds.** On noon7, 14 of 27 signature rounds selected one to two
signatures of degree 15–26, each of whose rows met the 1-singular condition,
yet each built a closure of 4000–16000 reducer rows: 85% of all matrix rows.
msolve consumes such signatures before building its matrix; SPEC step 3 allows that only under a documented invariant covering
smaller signatures of the same round. When every selected row meets the
condition, their leading monomials are distinct, and the reducer row of each
selected leading monomial is dropped by the signature bound or duplicates the
selected row's signature, the matrix would leave every leading monomial in
place and yield no element and no syzygy signature. The round is then skipped
(`Signature.prepare`, counter `inertRounds`). noon7 matrix rows fall from
122850 to 24221; through degree 14 the matrices now equal msolve's
(`5554 × 7092` against `5543 × 7080` at degree 14).

**Frame work caps.** The delayed prime-field and sparse F2 elimination frames
declined any matrix whose charged work exceeded `2^34`. A declined frame
discards its work and continues in the Lean-scheduled reference route, which
for more than 65536 columns uses the immediate native scan: on eco14 a
`121293`-column matrix of 1024 targets took 4 s in the frame before declining
and 50 s after. Both caps are now `2^36`; the `2^38` shape bound and the
dimension ceilings are unchanged. None of the timed cases reaches either cap.

## Cactus inputs

Single runs, five at a time on the shared host, without a leased CPU. They are
host observations, not comparisons. Times in seconds (`basisNanos`).

| input | msolve | plain F4, slice 4 kernel | plain F4, this branch | signature, this branch |
|---|---:|---:|---:|---:|
| eco14, GF(32003) | 36.6 | 499 | 199 | 327 |
| eco14, GF(2^31 - 1) | 62.7 | 529 | 209 | 319 |
| cyclic10, GF(2) | 105.8 | > 1800 | > 1800 | rejected (characteristic 2) |

Both routes return the same basis for eco14-15 (2852 polynomials).

**eco14, signature route.** msolve's signature run hands over to F4 after its
second round (`hands over to F4 (early round)`); nearly all of its 36.6 s is
plain F4. Hex's signature route never hands over and runs 147 rounds, up to 25
per degree, because new elements of falling degree reopen the degree class;
each round rebuilds a closure of up to 84000 rows. The fix is the handover
rule, for slice 2.

**eco14, plain F4.** msolve eliminates one matrix per degree (7622 pairs into
`67995 × 64952` at degree 8; 5643 pairs into `120234 × 119076` at degree 9).
Hex selects at most `batchSize = 1024` pairs per round, so degree 8 takes 8
rounds of about 55000 rows and degree 9 about 6 rounds of 115000 rows, each
repeating symbolic preprocessing. Before the cap change each degree-9 round
declined the delayed frame and took about 55 s; now about 4–8 s. The remaining
gap is the batch limit and frames above 131072 columns, which still take the
reference route (msolve's degree-10 matrix has 189738 columns).

**cyclic10, GF(2).** `binaryPivots` defaults to false, so every F2 matrix above
4096 columns uses the reference route with byte scans; in 1800 s Hex reached
49 rounds with matrices of up to `252526 × 344692`. With
`--binary-pivots true` the sparse F2 frame serves the smaller matrices, but
matrices of 1024 targets still decline, and Hex had not finished after
2400 s. msolve's largest matrix is `356281 × 366135` with 6376
pairs. Coverage here needs the F2 frames for large target counts, and the
binary-pivot default is a routing decision.

## Remaining cost

A sample of noon7 in the signature route after the inert-round change (368
samples) attributes 28% to the rest of symbolic preprocessing, 10% to pair
installation, 9% to reducer products, 9% to the matrix step, 7% to selection
and 11% to final interreduction. In plain F4 on kat11, the elimination kernel
is 63%, and Hex's matrices are larger than msolve's: its largest is `12418 × 12490`
against msolve's `4365 × 5354`, over 13 rounds against 11. The batch limit and
the reducer choice are the candidates.
