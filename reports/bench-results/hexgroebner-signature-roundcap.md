# HexGroebner signature route: labelled rounds against the round cap

Labelled round counts that justify `Signature.F4.roundCap = 10⁶`. Rounds were
counted on base `6cdb9e783` (`hexgroebner_compute`, binary sha256
`521c180090b3…`) with a local trace of each round's ordinal (`trace.patch`,
binary sha256 `cdb5914d080d…`); the equivalence sweep used the capped binary
(sha256 `cb9b5acb16c4…`). Raw records, the trace patch and the counting
scripts are in
[`raw/hexgroebner-signature-roundcap.tar.xz`](raw/hexgroebner-signature-roundcap.tar.xz)
(sha256 `0326ea2af0b9d482eb36892ed70ad3861d56ef6ab4df733dcd9dbee519991aa9`).

## Method

Every input of the frozen corpus (90 primary, 27 held out, 9 lex, three
primes), plus the eight generated inputs of #11241 at the default batch size,
was run once per route under unbounded allowances with a 300 s limit. The
largest round ordinal traced before exit or timeout is recorded; a timed-out
run gives a lower bound on its labelled rounds. Contexts the signature route
rejects (characteristic two, lex) have no labelled rounds. These are
correctness and counting runs, not timing measurements.

## Labelled rounds

| batch size | route | completed runs: max | runs stopped at 300 s: max |
|---|---|---:|---:|
| 1024 (default) | `.auto` | 40 (kat14) | 17 (kat15) |
| 1024 (default) | `.signature` | 42 (reimer6) | 207 (eco14) |
| 1 | `.auto` | 18520 (dense-quadratic12, held out) | 3278 (kat14) |
| 1 | `.signature` | 18520 (dense-quadratic12, held out) | 19907 (KLYZ22) |

Without the time limit, `.signature` completes KLYZ22 mod 32003 in 247 rounds;
KLYZ12 mod 32003 had reached 247 rounds at 3600 s.

The cap is 25000 times the largest default-batch `.auto` count and 50 times
the largest batch-1 count. A cap near 10⁴ would fire at batch size 1, as the
batch-1 cyclic-6 conformance run does at 10³.

## Correctness

`groebner_signature_check.py` with the capped binary on the 126 corpus inputs:
- `--route-under-test auto`: 115 equal plain F4's basis, 0 mismatches, 0
  `capped`; the other 11 (cyclic10, eco14 and eco15 at odd primes, kat14,
  kat15) time out, as on the base. The handover reason and round equal the
  base's on all 117 inputs both complete.
- `--route-under-test signature`: 104 ok (56 equal plain F4's basis, 48
  rejected contexts), 0 mismatches, 0 `capped`; the signature route times out
  on the other 22, as on the base.
