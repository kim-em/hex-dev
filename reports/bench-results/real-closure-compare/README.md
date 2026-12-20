# Real-closure fixed `compare` groups over canonical semantic results

**Measured.** One lean-bench `compare` run for each of the three SPEC
comparisons that previously relied only on custom paired arms. The
comparisons are nested clean versus eager storage, trivial-path delegation
against the real-algebraic backend, and midpoint/dyadic versus infinitesimal
samples. Each arm computes the same mathematical result by its own route. It
returns a hash of a representation-independent encoding of that result, so
the `agreement` line is a semantic check. The existing registrations in the
same drivers are unchanged.

| Group | Driver (executable) | Arms | Hashed result |
| --- | --- | --- | --- |
| Nested clean/eager, depths 1 and 2, four multiplication steps | `bench/HexRealClosure/NestedNormalization.lean` (`hexrealclosure_nested_normalization`), `Measure.Compare.Depth{1,2}` | `clean4`, `eager4` | `Measure.key`: the value's `normal` encoding (every level reduced modulo the monic minimal quadratic of its generator) and its sign |
| Trivial delegation, `(X² − 2)⁴` and `(X² − 2)(X² − 3)` | `bench/HexRealClosure/TrivialMeasurements.lean` (`hexrealclosure_trivial_bench`), `Compare.{Multiplicity4,Quadratic4}` | `generic`, `canonical` | `key`: for each sorted root, its canonical minimal polynomial, its rank among that polynomial's real roots and its multiplicity |
| Samples at gap 4 | `bench/HexRealClosure/SampleMeasurements.lean` (`hexrealclosure_samples_bench`), `Compare.Gap4` | `midpoint`, `dyadic`, `infinitesimal`, `localSigns` | `key`: the sample value's sign and the signs of both original boundary polynomials there |

The sample methods return different points in different contexts, so they
share the sign condition, not the point. The nested registrations above
`Measure.Compare` hash each arm's stored representation and so carry
different expected hashes per arm. The trivial and sample registrations
outside `Compare` return the constant 1 after their independent checks. The
`Compare` arms of the trivial and sample drivers keep those independent
checks.

Each pair pins the same `expectedHash` on every arm, so an arm that computes
a different result fails `verify` and `compare`. Each driver also has one
`#guard` that evaluates both arms' keys during the build:
- nested clean versus eager at depth 1 with two steps;
- trivial generic versus canonical on `(X² − 2)²`;
- samples midpoint versus infinitesimal at gap 0.

These are fixed functional registrations without a scaling model. The timings
in the records are observations of single fixed inputs, which include the
key computation. They are not an ablation; the clean/eager, trivial and
sample timing claims remain with the measurements linked from the
[Phase 4 report](../../real-closure-phase4.md).

**Source.** Commit `f0e6104122`. The records show `git_dirty: true` only
because this output directory was untracked when they were written.

**Commands.** From the repository root, after
`lake build hexrealclosure_nested_normalization hexrealclosure_samples_bench hexrealclosure_trivial_bench`,
with `LEAN_BENCH_HOST=dev-desktop`, each process pinned to CPU 122 with
`taskset -c 122` and a 900-second `timeout`. `D` is
`reports/bench-results/real-closure-compare`.

```sh
N=Hex.RealClosure.NestedNormalization.Measure.Compare
S=Hex.RealClosure.SampleMeasurements.Compare.Gap4
T=Hex.RealClosure.TrivialMeasurements.Compare
.lake/build/bin/hexrealclosure_nested_normalization compare $N.Depth1.clean4 $N.Depth1.eager4 --export-file $D/nested-depth1.json
.lake/build/bin/hexrealclosure_nested_normalization compare $N.Depth2.clean4 $N.Depth2.eager4 --export-file $D/nested-depth2.json
.lake/build/bin/hexrealclosure_samples_bench compare $S.midpoint $S.dyadic $S.infinitesimal $S.localSigns --export-file $D/samples-gap4.json
.lake/build/bin/hexrealclosure_trivial_bench compare $T.Multiplicity4.generic $T.Multiplicity4.canonical --export-file $D/trivial-multiplicity4.json
.lake/build/bin/hexrealclosure_trivial_bench compare $T.Quadratic4.generic $T.Quadratic4.canonical --export-file $D/trivial-quadratic4.json
```

Standard output is in `<name>.stdout` and standard error, empty in every run,
in `<name>.stderr`.

**Results.** Every run exited 0 and printed
`agreement: all functions agree on output`. Every point has status `ok`, and
every arm's `expected_hash_check` is `match`.

| Record | Common hash | Arm medians (5 repeats) |
| --- | --- | --- |
| [nested-depth1](nested-depth1.json) | `0x752e9953970142a2` | clean 231.055 µs, eager 223.180 µs |
| [nested-depth2](nested-depth2.json) | `0xf59a97ffc9d1c3b6` | clean 49.988 ms, eager 16.407 ms |
| [trivial-multiplicity4](trivial-multiplicity4.json) | `0x753ac11d0b422fca` | generic 1.038 ms, canonical 1.134 ms |
| [trivial-quadratic4](trivial-quadratic4.json) | `0x5c4d1497e2fb9366` | generic 5.967 ms, canonical 1.923 ms |
| [samples-gap4](samples-gap4.json) | `0xc3fa72a04dfa2aa0` | midpoint 634.807 µs, dyadic 1.817 ms, infinitesimal 374.559 µs, localSigns 28.357 µs |

The common hashes were first read from one unpinned `compare` run per group
at the same source, with placeholder expected hashes. Each of those runs
printed the same agreement line and the hashes above. They are kept outside
the repository with the other scratch output.
