# HexGroebner wide elimination frames

The #11172 driver (sha256 `307415d1e14d…`) against this branch's driver
(sha256 `8fb5ca4e7833…`) and default msolve 0.11.0 (`-v 2 -g 2 -t 1`, binary
sha256 `b7805574861c…`). All Hex ceilings at `2^50`, degree reverse
lexicographic order. The measured driver predates the last commit, which
changes only test instrumentation hooks and a pointer-width guard on the retry.
Raw samples, the measurement scripts, the frame traces
and the microbenchmark are in
[`raw/hexgroebner-wide-frames.tar.xz`](raw/hexgroebner-wide-frames.tar.xz)
(sha256 `734c15795c93cadede7c6684125e21067c701fbf45445ce89b24604960c002ba`).
The inputs are those of the
[bookkeeping measurements](hexgroebner-signature-bookkeeping.md).

## Changes

- Delayed prime-field frames admit up to `2^20` columns and `2^20` known
  reducers, the sparse F2 frame's ceilings, instead of 131072. msolve's eco14
  degree-10 matrix has 189738 columns; Hex's eco14 matrices reach 201532
  columns over GF(32003).
- Delayed and sparse F2 frames use a `2^42` shape bound instead of `2^38`.
  Their charged-work cap stays `2^36`. The shape bound contains
  `targets * (targets + 3) * columns`, so the old bound refused every
  1024-target F2 frame wider than about 2^18 columns before any work. Each
  delayed accumulator cell stays below `2^52` for primes below `2^16`.
- Frames wider than 131072 columns detect duplicate reducer heads when they
  install the reducers, as sparse F2 frames already did, instead of with a
  131072-column stack bitmap.
- A packed F2 frame that declines is retried once as a sparse F2 frame. The
  packed selection uses a lower bound on its four-row table savings, so it
  could keep a frame whose exact word cost then exceeded the packed `2^34`
  cap. That frame then left the native kernel entirely.
  `Elimination.attemptPortable` and the C entry make the same retry.
- Admission also checks the frame's private scratch payload, matching the
  native frame. Before this, such frames failed later, in the final payload
  check.

The signature route needs no change for wide matrices.
`Native.Signature.admitted` already accepts `2^20` columns and `2^24` rows.
Only its final interreduction goes through these frames, and it gets the
widened limits.

## Results

Two trials alternating `ABM` and `MBA` on one leased CPU. The basis was the
same in every Hex sample of a case. Times are `basisNanos` and msolve's
`overall(elapsed)`, in seconds.

| case | #11172 | this branch | msolve |
|---|---:|---:|---:|
| f4: eco14 over GF(32003) | 249.0, 231.7 | 131.6, 103.4 | 52.5, 39.6 |
| f4: eco14 over GF(2^31 - 1) | 263.7, 229.1 | 115.2, 108.7 | 66.6, 76.3 |

Over GF(32003), the two widest eco14 matrices (201532 and 192825 columns, about
197000 reducers) now run as native delayed frames in 6.8 s and 4.3 s. Before,
they ran in the Lean reference continuation.

cyclic10 over GF(2), plain F4 with `--binary-pivots true`, single run on a
leased CPU: 3444 s wall (msolve: 105.9 s). The run retained only the end of
the driver's output, so its `basisNanos` and basis digest were lost; the time
is wall time including output. #11172 with the same options was stopped at
2400 s without a result, as was this branch before the packed-to-sparse retry.
Neither stopped run measures how long it would have needed.

Every 1024-target frame is now native. The remaining cost is the sparse F2
reduction itself. In the traced run, 44 of 167 frames charged more than 10^10
pivot visits. The 16 that charged more than 3·10^10 had 102160–259924
columns and took 35–51 s each, close to the `2^36` cap. A standalone
microbenchmark of the same scan pattern (`micro/acc.c`) found that one-byte
parity cells save only 12% over the current eight-byte cells (7.0 s against
8.0 s, four alternating runs), so they were not kept. Matching msolve here
needs fewer pivot visits per target, not cheaper visits.

The standard cases guard against regressions. They ran ten trials of
`ABM`/`MBA`, with one unchanged rerun because the first run was
inconclusive. Both runs are retained. The other measurements and builds were
running on the host at the same time, so the intervals are wide. Every
interval in the rerun contains 1.

| case | #11172 s | this s | this / #11172 | rerun: #11172 s | this s | this / #11172 |
|---|---:|---:|---:|---:|---:|---:|
| kat11 | 0.343 | 0.333 | 0.989 [0.792, 1.234] | 0.332 | 0.344 | 0.969 [0.836, 1.123] |
| kat12 | 1.780 | 1.889 | 1.110 [1.006, 1.224] | 1.598 | 1.603 | 1.036 [0.969, 1.107] |
| dense-quadratic10 | 0.208 | 0.231 | 1.041 [0.948, 1.144] | 0.217 | 0.212 | 1.084 [0.852, 1.379] |
| noon7 | 0.176 | 0.175 | 0.871 [0.716, 1.059] | 0.158 | 0.159 | 0.937 [0.839, 1.047] |
| cyclic7 | 0.538 | 0.518 | 0.929 [0.819, 1.054] | 0.423 | 0.412 | 0.919 [0.788, 1.072] |
| eco11 | 0.857 | 0.826 | 0.894 [0.748, 1.068] | 0.719 | 0.711 | 1.057 [0.944, 1.184] |
| minrank q7 | 0.069 | 0.072 | 1.061 [0.854, 1.320] | 0.069 | 0.088 | 1.167 [0.985, 1.384] |
| f4: kat11 | 1.521 | 1.574 | 0.998 [0.879, 1.133] | 1.460 | 1.468 | 1.007 [0.875, 1.159] |
| f4: cyclic7 | 0.174 | 0.152 | 0.987 [0.827, 1.177] | 0.135 | 0.150 | 0.981 [0.776, 1.240] |
| f4: eco11 | 0.537 | 0.538 | 0.889 [0.708, 1.116] | 0.476 | 0.492 | 1.062 [0.906, 1.244] |
| f4: noon7 | 0.315 | 0.312 | 1.055 [0.843, 1.320] | 0.265 | 0.264 | 1.012 [0.953, 1.074] |

Medians of candidate time; ratios are 95% t-intervals of the mean log ratio.

## Corpus

`scripts/bench/groebner_signature_check.py` ran on the 126 inputs of the
fixed comparator corpus and the 5 first-slice inputs, with a 300 s limit per
route. Plain and signature F4 gave the same basis on all 61 inputs where
both finished. Singular independently confirmed 58 of those bases and timed
out after 120 s on the other three (kat12 and both dense-quadratic12 copies).
The signature route correctly rejected the 48 lexicographic or GF(2) inputs.
22 inputs exceeded 300 s on at least one route. Every record has the same
status as #11172's.
