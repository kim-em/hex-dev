# Full gathering before and after generator caching

**Measured.** Complete root gathering over independent owners, comparing the
baseline implementation (exact-context reuse only, source
`eaf52227f509d9cf1550295268e0ef374730c4a8`) with the cached selected-generator
search (source `269a7c5656edc8500a41ec736a4a277c40e708a5`). Setup is outside
timing; a second untimed gathering checks every returned owner equation and
positive selected embedding.

**Inputs.** Owners select the positive root of `X^d − p` for successive primes
`p = 2, 3, 5, …`: degree 2 with 2, 4, 6, 8 owners and degree 4 with 1, 2, 3, 4
owners (product of defining degrees at most 256).

**Drivers.** Both recorded heads ran with a locally modified
`bench/HexRealClosure/Bench.lean`; the drivers that ran are archived here as
`baseline-Bench.lean.txt` and `cached-Bench.lean.txt`.

**Command.** `hexrealclosure_bench gather-timing DEGREE OWNERS 1` in each
arm's checkout, driven by [measure.py.txt](measure.py.txt): two trial-major
trials, adjacent baseline/cached then cached/baseline arms, one automatically
leased CPU. [metadata.json](metadata.json) records sources, executable hashes,
host load and affinity; [results.json](results.json) retains all 32 samples.

**Result.** The cached search was slower in seven of the eight family means
(ratios 0.97 to 2.39); the table is in
[the root-reuse report](../../real-closure-root-reuse.md#full-gathering-comparison).

**Disposition.** Documented cost of a retained feature. On independent roots the
search finds nothing to reuse and pays its candidate checks and image upkeep;
on shared roots ([reused-owners-valid](../real-closure-gather-reused-owners-valid/README.md))
it avoids repeated extensions and wins by up to four orders of magnitude.
Production keeps checked reuse. These are historical observations of the
recorded sources, not a measurement of current main.
