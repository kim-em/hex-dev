# HexGroebner signature route on minrank: rows and bookkeeping

Source `55f2cf5a1` (`hexgroebner_compute`, binary sha256 `521c180090b3…`)
against its base `c2fa5f556` (the `Route.auto` handover of #11241, binary sha256
`22612ded6afd…`). Raw samples, the handover comparison, the basis checks and the
local timing instrumentation are in
[`raw/hexgroebner-signature-minrank-v3.tar.xz`](raw/hexgroebner-signature-minrank-v3.tar.xz)
(sha256 `f46fa6e0705912d0f8de471c9318ff6807cccf8f2e49a5708e679078b844daca`).

## Diagnosis

### Rows per round agree with msolve's signature F4

msolve 037477e3, `-g 2 -t 1 -l 2 -v 2`, against Hex's signature route traced
per round (rows × columns):

| input | route | rounds |
|---|---|---|
| minrank q4 | msolve signature | 22×54, 48×72, 77×105 |
| minrank q4 | Hex signature | 22×54, 50×72, (2 set-aside 1-singular signatures, no matrix), 77×105 |
| minrank q4 | msolve plain | 6×35, 23×55, 40×63, 38×64 |
| minrank q4 | Hex plain | 22×54, 40×63, 38×64 |
| minrank q6 | msolve signature | 87×249, 224×371, 273×423, 176×353, 155×342 |
| minrank q6 | Hex signature | 87×249, 224×371, 273×423, 176×353, 155×342 |
| minrank q6 | Hex plain | 87×249, 234×371, 323×431, 324×441, 254×426 |

Hex therefore builds no rows that msolve's `sg_round` would not. The earlier
figure of 161 rows against 121 predates the signature F4 slice-5 changes. On q4,
signature F4 itself needs more rows than plain F4 (149 against 100; msolve 147
against 107). Its last round has 4 selected rows, all reducing to zero, and 73
reducer rows over 105 columns, where plain F4's has 6 pairs and 32 reducers
over 64 columns. Step 4 of the SPEC takes each column's reducer from the
element of least ratio, because that gives the smallest reducer signature, so the
reducer is admissible for the most rows. On q4 these elements are the dense input
quartics, so the closure covers almost every monomial of degree at most 7.
Plain F4 takes newer, sparser reducers. No sound criterion removes that round:
its four signatures are genuine zero reductions of an overdetermined system,
and msolve reduces the same four.

### On q6 the cost is bookkeeping, not the kernel

Traced phase times (µs, one run each, host load about 80; local
instrumentation, not committed):

| phase | plain F4 | signature route (base) |
|---|---:|---:|
| symbolic preprocessing (plain: includes pair selection) | 4589 | 3951 |
| elimination | 4394 | 3306 |
| pair installation and labelled bookkeeping (plain: commit) | 856 | 3250 |
| final interreduction | 1505 | 1785 |

The signature route builds fewer rows (915 against 1222), and its
preprocessing and elimination are both cheaper. The signature matrix kernel is
not slower per row on these sizes. The loss is installing pairs and syzygy
signatures, selection, and an interreduction of less reduced elements. Of the
1268 pending signatures created on q6, 816 are discarded by the syzygy
criterion only at selection, after later syzygy signatures arrive, yet each was
interned as a monomial when its pair was installed.

## Change

A pending pair signature is stored as the three monomials `a`, `b`, `c` of its
Schreyer monomial `lcm(a, b)·c / a` (`Signature.Pending`), with its exponent
bound checked and its degree computed when it is installed. When a degree class
has at most `batchSize` pending copies it is taken whole, and selection applies
the syzygy criterion to each copy before interning it. The syzygy sets do not
change during selection. Only the survivors are interned, sorted and
deduplicated. A larger class is interned whole, as before. The selected signatures, their
order, the rows and the bases are unchanged; `syzygySignatures` now counts
discarded copies and `rewritten` repeats among the survivors. No criterion is
added or changed. The buffers of the labelled state are moved out before they
are updated.

## `.auto` / plain F4

`scripts/bench/groebner_ab.py`, adjacent AB/BA pairs on one automatically
leased CPU, 8 pairs per input, every completed sample kept. The first `v3`
session ran during a full `lake build` of the repository (1-minute load 190 to
237 on 192 CPUs; pair ranges up to 0.53–2.68). It was inconclusive and was
rerun once, unchanged, at load 112 to 116. Both are reported. The `v2` column
is the intermediate source `85bb9c8b7` (load about 165). It differs from
`55f2cf5a1` only in the review fixes (the reducer cutoff before interning, merge
sort and the exponent bound) and is reported as an earlier observation.

| family | base | v2 | v3 | v3 rerun |
|---|---:|---:|---:|---:|
| minrank q6 | 1.010 | 0.968 | 1.035 | 1.007 |
| minrank q7 | 0.959 | 0.896 | 0.956 | 0.932 |
| noon | 0.680 | 0.612 | 0.658 | 0.651 |
| minrank q4 | 1.455 | 1.353 | 1.297 | 1.437 |
| dense-quadratic | 0.656 | 0.616 | 0.630 | 0.670 |
| kat | 0.604 | 0.576 | 0.645 | 0.611 |
| positive-dimensional | 1.014 | 1.008 | 1.006 | 1.001 |
| triangular | 1.029 | 0.988 | 0.953 | 1.044 |
| cyclic | 1.020 | 1.061 | 1.011 | 1.073 |
| reimer | 1.011 | 1.041 | 1.051 | 1.052 |
| eco | 0.999 | 1.007 | 1.004 | 0.989 |
| KLYZ | 0.997 | 0.997 | 0.998 | 1.005 |
| **equal-family mean, primary** | **0.928** | **0.900** | **0.916** | **0.931** |
| dense-quadratic 8, 10 (held out) | 0.567, 0.347 | 0.526, 0.352 | 0.545, 0.369 | 0.556, 0.349 |
| positive-dimensional 7, 9, 11 (held out) | 0.999, 1.370, 1.093 | 1.021, 0.960, 1.018 | 1.090, 1.028, 1.046 | 0.972, 0.981, 1.007 |
| sparse-structured 6, 8, 10 (held out) | 0.991, 1.048, 1.075 | 1.038, 1.089, 1.023 | 0.870, 1.310, 1.286 | 1.029, 0.996, 1.056 |
| **equal-family mean, held out** | **0.870** | **0.825** | **0.876** | **0.819** |
| triangular8 lex | 0.849 | 0.980 | 0.913 | 0.982 |

The base column is the base binary's own `.auto`/plain run in the `v2` session.
Positive-dimensional, triangular and sparse-structured inputs hand over before
the first signature round (`binomial`, `coprime`) or run plain F4 (`context`),
so this change cannot affect them. Their spread across sessions (0.85 to 1.37
on inputs below 1 ms) is the measurement noise of this host.

New/base `.auto`, same session (rerun): minrank q6 0.954 (0.950 and 0.900 at the
two primes), q7 0.962, q4 1.027, noon 0.961, cyclic 0.991; primary equal-family
mean 1.006 and held out 0.934. The handover-only families run code that does not
differ between the two binaries, and they again show ±14% between sessions.

## Correctness

- `groebner_signature_check.py --route-under-test auto` with the measured binary
  gives plain F4's complete reduced basis on 123 of 134 inputs (primary, held
  out, lex, all three primes and the eight generated inputs of #11241). eco14
  over F₂ timed out at 120 s during the loaded session and passed alone
  (`check-eco14-2.jsonl`). The other 11 (cyclic10, eco14 and eco15 at odd primes,
  kat14, kat15) time out on both routes, as before.
- `--route-under-test signature` agrees with plain F4 on every input it completes
  (112). The rest time out on the signature-only route.
- The `.auto` handover reason and round equal the base binary's on all 134 inputs
  (one base run timed out under load).
- `scripts/ci/check_groebner_handover.py` still finds `work` at round 6 on kat16
  and kat17 at both primes.
