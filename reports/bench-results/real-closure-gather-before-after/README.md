# Earlier full-gathering schedule (incomplete)

**Measured.** Full gathering before (`eaf52227f509d9cf1550295268e0ef374730c4a8`)
and after (`269a7c5656edc8500a41ec736a4a277c40e708a5`) generator caching, plus
one profile of the cached arm.

**Inputs.** Positive roots of `X^d − p` for successive primes; the schedule
planned degree 2 and 4 with 4, 8, 12, 16 owners.

**Drivers.** Both recorded heads ran with a locally modified
`bench/HexRealClosure/Bench.lean`; the drivers that ran are archived here as
`baseline-Bench.lean.txt` and `cached-Bench.lean.txt`.

**Command.** `hexrealclosure_bench gather-timing DEGREE OWNERS 1` per arm via
[measure.py.txt](measure.py.txt), two trial-major trials with adjacent
baseline/cached arms. [results.json](results.json), [metadata.json](metadata.json),
[interrupted-case.json](interrupted-case.json) and `setup-failure.log` retain
every attempt; the profile is described by `cached-eight-profile*.{json,txt,log}`
and [profile.py.txt](profile.py.txt).

**Result.** The quadratic four- and eight-owner pairs completed. The quadratic
twelve-owner baseline ran 7,399 s without completing and was terminated
(return code −15); the remaining cases were not run. The 99 Hz profile of one
cached eight-owner run attributes about 40% of exclusive samples to allocation
and reference-count release.

**Disposition.** Superseded by the bounded schedule in
[gather-bounded](../real-closure-gather-bounded/README.md), which keeps the
eight-owner endpoint and caps the product of defining degrees at 256. The
profile has no recorded source head or binary hash, so it is not used as an
exact-head attribution.
