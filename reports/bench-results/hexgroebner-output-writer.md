# HexGroebner: direct interchange writer

This compares `origin/main` at `2b0203770` with the native interchange writer. Raw samples, metadata and the output SHA-256 lists are in
[`raw/hexgroebner-output-writer.tar.xz`](raw/hexgroebner-output-writer.tar.xz)
(sha256 `f942c1a452059c99f4c46b9dbe92af2aa5e871523c66a4b3a7bbc523ef124781`).

## Change

- **`Native.Raw.encode`** (`HexGroebner/NativeRaw.lean`, C in `ffi/raw_decode.c`). It returns `out` followed by the numeric basis `[[[[e,…],c],…],…]`.
  - The Lean definition is the reference: it is the previous driver loop (`pushNat`, `ByteArray.push`).
  - The native provider makes one pass. It writes into a buffer that doubles whenever a term might not fit, then trims the buffer to the bytes written.
  - Exponents beyond the scalar range are printed exactly: the quotient by 10^18, then an 18-digit zero-padded remainder.
- **Drivers** (`Driver/Run.lean`, `Driver/Sampled.lean`). Responses are `ByteArray` lines written by `IO.FS.Stream.write`.
  - This drops the `String.fromUTF8!` revalidation of the whole buffer, the `String` copies, and `IO.println`'s length scan.
  - Error responses go through the same path.
- **`scripts/bench/groebner_ab.py`**. The spawn helper now also reports the child's user+system CPU time (`cpu_nanos`), and `summary` prints a "Process CPU B/A" column per input and per family.
  - At load averages of 150–200 on this host, process wall time varies by hundreds of milliseconds, so CPU time is the usable whole-process metric.

## Output is byte-identical

Every corpus input was run under `.auto`, and every input outside the eight large families under `.f4` as well: 156 runs with a 900 s timeout. 154 completed, including eco15-31 (938 MB), kat14-31 (963 MB) and kat14-15 (853 MB). cyclic10-15 and cyclic10-31 timed out on both arms. In every completed run, the stdout of base and candidate have equal SHA-256 once the `candidateNanos` value is removed. Exit codes are equal, including the exhausted runs.

`PolynomialBatchConformance.encodeChecks`, run from `NativeChecks`, checks the native output against an independent `Nat.repr`/`intercalate` rendering. Its cases:
- the empty basis and empty polynomials;
- arity zero;
- the scalar boundaries 2^63−1, 2^63, 2^64−1 and 2^64, plus 10^18, 10^36 and 3^100;
- the largest coefficient;
- bases that grow the buffer several times.

## Results

Every sample was collected with `scripts/bench/groebner_ab.py`: adjacent AB/BA pairs on one automatically leased CPU, `--route auto --work 1125899906842624 --variables 1000000` on both arms. Every completed sample is kept. Bases and every counter are equal in every pair.

- A is `origin/main` at `2b0203770`. No HexGroebner source differs between that commit and this PR's base.
- B is this change.
- Load is the 1-minute load average on 192 CPUs. Ratios are geometric means of paired ratios.
- "Outside candidate" is process CPU minus `candidateNanos`. That is exactly the part this change touches: input parsing, the decoded basis's encoding and the write. `candidateNanos` itself covers identical code in both arms.

`wr2`, 6 pairs, load 145–150:

| input | outside candidate A → B (ms, medians) | outside B/A | process CPU B/A | peak RSS A/B MiB |
|---|---:|---:|---:|---:|
| dense-quadratic10-15 | 98.4 → 48.8 | 0.492 | 0.849 | 69/66 |
| dense-quadratic8-31 | 19.1 → 14.8 | 0.796 | 0.884 | 18/17 |
| minrank_d_2_p_2_q_7_r_2-15 | 32.0 → 21.1 | 0.658 | 0.887 | 29/26 |
| noon7-15 | 23.6 → 16.2 | 0.670 | 0.955 | 27/26 |
| eco11-31 | 50.8 → 31.0 | 0.611 | 0.953 | 48/48 |
| eco11-2 | 10.9 → 9.0 | 0.839 | 0.992 | 20/18 |
| reimer7-15 | 51.4 → 30.9 | 0.594 | 0.997 | 92/89 |
| kat8-31 | 12.1 → 11.1 | 0.924 | 0.969 | 14/14 |
| cyclic7-31 | 20.6 → 16.8 | 1.056 | 0.996 | 24/24 |
| cyclic7-2 | 9.4 → 8.5 | 0.908 | 0.985 | 18/18 |
| KLYZ22-15 | 19.2 → 16.2 | 0.867 | 1.015 | 66/66 |
| triangular10-15 | 6.5 → 6.7 | 1.039 | 1.031 | 12/12 |
| positive-dimensional10-15 | 6.5 → 6.8 | 1.044 | 1.048 | 12/12 |

Equal-family mean of process CPU: **0.971**. By family:

| family | ratio |
|---|---:|
| dense-quadratic | 0.866 |
| minrank | 0.887 |
| noon | 0.955 |
| kat | 0.969 |
| eco | 0.972 |
| cyclic | 0.991 |
| reimer | 0.997 |
| KLYZ | 1.015 |
| triangular | 1.031 |
| positive-dimensional | 1.048 |

`wr2r` is the one unchanged rerun of the three rows above 1.0, 6 pairs:

| input | outside candidate B/A | process CPU B/A | load |
|---|---:|---:|---:|
| KLYZ22-15 | 0.771 | 1.024 | 109 |
| triangular10-15 | 0.941 | 0.889 | 290 |
| positive-dimensional10-15 | 0.878 | 0.878 | 290 |

- triangular and positive-dimensional are 7–9 ms processes, mostly startup, and their outputs are a few hundred bytes. Their ratios flip between the two sessions.
- On KLYZ22, the outside-candidate part is faster in both sessions (0.867, 0.771). The process ratio of 1.015–1.024 comes from `candidateNanos` (1.018, 1.030), which times identical code.

`wrk14`, kat14-15, 2 pairs, load ~150. Its output is 853 MB:

| | A | B |
|---|---:|---:|
| outside candidate CPU (s) | 7.34, 7.35 | 2.54, 2.81 (ratio 0.364) |
| peak RSS (MiB) | 3849 | 3151 (−18%) |

Its candidate ratio is 1.033–1.156 on identical code, which is host noise.

The earlier session `wr1` is in the archive too.

- `wr1` used a two-pass first version of the writer, before the CPU-time column existed.
- At load 175–205, its process wall ratios ranged from 0.71 to 1.06 on identical candidate code.
