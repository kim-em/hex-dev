# HexGroebner signature F4: trailing 1-singular rows set aside

Source `f1cff7911` (`hexgroebner_compute`, binary sha256 `799de0f9b08a…`) against
`517f4a741` (`ecfb88cb2018…`, the base). The corpus runs used an intermediate
binary (`3f18a6bee82b…`) that differs only in the work floor, `2^30` instead of
`2^29`. On every corpus input that binary takes the same handover decision as
the final one. All ceilings are `2^50`, with one thread. The raw samples,
handover decisions, traces, msolve logs, profile and scripts are in
[`raw/hexgroebner-signature-singular-f1cff7911.tar.xz`](raw/hexgroebner-signature-singular-f1cff7911.tar.xz)
(sha256 `1a70fcfb7b6b901a9a226e1f75e4ccbf957b8395c159caef946795e9271eb328`).

## Method

- Arms ran adjacently on one leased CPU, and trial order alternated (AB/BA).
- Hex time is `candidateNanos`.
- Intervals are 95% t-intervals of the mean log ratio over trials.
- Every completed sample of every arm returned the same basis.
- The host was shared with other work throughout.

## noon

On noon7 the per-round new-element and zero-reduction counts of Hex and msolve
already agreed. Hex built 122177 signature-phase rows over 27 rounds; msolve
built about 19100:
- After degree 15, eleven rounds each selected about one signature and produced
  no new element. Each one built between 4000 and 16000 rows.
- Those rounds were 1-singular rows and their reducer closures.
- msolve's `sg_round` drops a 1-singular row before symbolic preprocessing.
  Hex kept the row in the matrix and decided it after reduction.

Hex now sets aside the 1-singular selected rows that lie above every retained
selected row. A set-aside row has no matrix row, so no other row of the round
depends on it. After the round, each set-aside row is consumed unless a new
element of the round regularly top-reduces its leading monomial. In that case
it, and the set-aside signatures above it, return to the pending signatures.

noon7 now builds 19341 rows.

| input | base auto s | new auto s | new / base [95% CI] | new auto / plain [95% CI] |
|---|---:|---:|---|---|
| noon5-31 | 0.020 | 0.011 | 0.520 [0.509, 0.532] | 1.084 [1.075, 1.094] |
| noon6-31 | 0.121 | 0.051 | 0.423 [0.419, 0.428] | 1.033 [1.021, 1.046] |
| noon7-31 | 0.812 | 0.291 | 0.359 [0.352, 0.365] | 1.097 [1.068, 1.127] |
| noon7-15 | 0.836 | 0.295 | 0.353 [0.286, 0.434] | 1.109 [1.091, 1.128] |

The noon7-31 and noon6-31 base columns are six-trial development runs; the
other rows are two-trial corpus runs. The auto / plain column is six trials.

## minrank

minrank has no 1-singular rows. On minrank q7, Hex's per-round matrices equal
msolve's row for row: 144×459, 541×877, 1244×1597, 505×908, 396×820 and
354×796, with the same counts of new elements and zero reductions.

The remaining factor is constant per row:
- Hex: 0.12 s.
- msolve: 0.03 s in total, of which 3.3% is linear algebra.
- Plain Hex F4: 0.09 s.

Sampled stacks of the signature route:
- 54% in `SymbolicMatrix.ordered` elimination;
- 39% in plain F4's final interreduction of the 210 elements.

Both are elimination kernel costs, outside this change.

| input | auto / plain [95% CI] |
|---|---|
| minrank q6-31 | 1.395 [1.386, 1.404] |
| minrank q7-31 | 1.353 [1.337, 1.370] |
| minrank q7-15 | 1.248 [1.242, 1.255] |

## Work floor

With the old rule, the 1-singular rows of a degree's last pending signatures
formed a tiny trailing degree class, and that class became `Gate.previous`.
With the rows set aside, such a class has no elimination. It keeps the
previous class's work, as msolve keeps the multiply-adds of its last round
with a matrix.

The `2^30` floor had masked the tiny previous values. Without them, per-class
growth decides the work stop as it does in msolve:

| input | growth of degree 5 over degree 4 | degree 5 work (units) | msolve |
|---|---:|---:|---|
| kat14 | 15.2× | 1.2e8 | no handover |
| kat15 | 20.4× | 2.9e8 | no handover |
| kat16 | 26.0× | 6.0e8 | `work` in degree 5 |

A `2^29` floor (5.4e8) stops kat16 and kat17 in degree 5, as msolve does. It
keeps kat12 and kat14 in signature mode, as msolve does.
`scripts/ci/check_groebner_handover.py` now sees round 6 on kat16 and kat17 at
both primes.

Handover decisions over all 78 odd-prime corpus inputs, for the base, the
`2^30` binary and the `2^29` binary, with a 300 s timeout:
- Only two families differ.
- cyclic9 moves from `divisible` at round 15 to round 16. The bases agree,
  and the time ratio interval contains 1.
- kat14 at both primes: the base hands over on `work` at round 10, against
  msolve's choice. Both new binaries stay in signature mode, as msolve does.

| kat14-31 | s |
|---|---:|
| plain F4 | > 1200 (two timeouts) |
| base `auto` | > 1200 (two timeouts) |
| new `auto` | 227.5 (229.5, 225.5) |
| msolve | 51.6 |

## Corpus

The corpus ran two AB/BA trials of base against new `auto`, with a 300 s
timeout. There were no basis mismatches. Inputs with base below 1 ms are
omitted below; they are within noise.
- Faster: noon (table above) and kat14 (now completes, about 230 s against
  base timeouts).
- Equal: KLYZ12/13/22, cyclic7/9, dense-quadratic8/10/12 (also held out),
  eco11, kat8, minrank, reimer6/7/8. Point estimates are 0.92–1.09 and every
  interval contains 1, except two that lie just below it: KLYZ13-31 0.987
  [0.978, 0.996] and reimer6-15 0.981.
- Timeouts in both arms: cyclic10, eco14, eco15 and kat15.

The corpus also ran two signature-route trials of base against new, with a
120 s timeout, on 56 inputs. Ratios:
- noon: 0.35–0.53;
- cyclic7: 0.67 [0.61, 0.73];
- reimer6: 0.86 [0.84, 0.89];
- eco11: 0.95 [0.92, 0.99].

The remaining ratios are 0.97–1.12, in sub-millisecond noise.

Development cases, six trials, new / base `auto`:

| case | new / base [95% CI] |
|---|---|
| cyclic7 | 0.992 [0.987, 0.998] |
| kat11 | 1.007 [0.995, 1.019] |
| kat12 | 0.995 [0.979, 1.012] |
| eco11 | 1.005 [0.988, 1.022] |
| reimer7 | 0.995 [0.989, 1.001] |
| KLYZ22 | 1.003 [0.994, 1.013] |
| dense-quadratic10 | 1.003 [0.988, 1.019] |
