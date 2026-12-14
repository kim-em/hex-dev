# Fujiwara start square and coarse soft filter

The measurements behind
[hex-roots-performance.md § Fujiwara start square and coarse soft filter](../../hex-roots-performance.md#fujiwara-start-square-and-coarse-soft-filter).

- `threshold-sweep.jsonl`: one row per (family, degree, arm). Each row is a
  single `ZPoly.isolateComplexRoots?` call to `separationDepth` on the
  square-free core, pinned to one leased CPU. Both arms use the Fujiwara start.
  `exact-coarse` keeps the exact `T₀` test on squares with `prec < 32`, and
  `soft-coarse` tries the seeded soft count there at every size. `size` is the
  coefficient count, `load1` the host load average at launch, and `timeout_s`
  marks a call that exceeded 180 s.
- `paired.json`: two adjacent before/after rounds, the first ordered
  before/after and the second after/before. It records the wall time of each
  polynomial in ms and the median of five repeats for each fixed
  `hexroots_bench` registration, plus the one unchanged `runCertify` rerun.
  `protocol` records the pinning and the commits.
