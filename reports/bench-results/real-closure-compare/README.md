# Real-closure fixed `compare` groups over canonical semantic results

**Measured.** Five lean-bench `compare` runs covering three SPEC comparisons:
two inputs each for the first two comparisons and one for the third. The comparisons are nested clean versus eager storage, trivial-path delegation
against the real-algebraic backend, and midpoint/dyadic versus infinitesimal
samples. Each arm computes the same mathematical result by its own route and
returns a hash of a representation-independent encoding of that result, so the
`agreement` line compares semantic results. The existing registrations in the
same drivers are unchanged.

| Group | Driver (executable) | Arms | Encoded result |
| --- | --- | --- | --- |
| Nested clean/eager, depths 1 and 2, four multiplication steps | `bench/HexRealClosure/NestedNormalization.lean` (`hexrealclosure_nested_normalization`), `Measure.Compare.Depth{1,2}` | `clean4`, `eager4` | `Measure.result`: the value's `normal` encoding (every level reduced modulo the monic minimal quadratic of its generator) and its sign |
| Trivial delegation, `(X² − 2)⁴` and `(X² − 2)(X² − 3)` | `bench/HexRealClosure/TrivialMeasurements.lean` (`hexrealclosure_trivial_bench`), `Compare.{Multiplicity4,Quadratic4}` | `generic`, `canonical` | `canonical`: for each sorted root, its canonical minimal polynomial, its rank among that polynomial's real roots and its multiplicity |
| Samples at gap 4 | `bench/HexRealClosure/SampleMeasurements.lean` (`hexrealclosure_samples_bench`), `Compare.Gap4` | `midpoint`, `dyadic`, `infinitesimal`, `localSigns` | `condition`: the value's sign and the signs of both original boundary polynomials at the sample (for `localSigns`, their right-hand signs at the lower boundary) |

The sample methods return different points in different contexts, so they
share the sign condition, not the point. `localSigns` returns the right-hand
signs at the lower boundary, and its value is that boundary, which is positive
on these inputs. The nested registrations outside `Measure.Compare` hash each
arm's stored representation and so carry different expected hashes per arm.
The trivial and sample registrations outside `Compare` return the constant 1
after their independent checks. The `Compare` arms of those two drivers keep
the same checks: the trivial `check` of roots and multiplicities, and the
sample sign condition `(1, [1, -1])`.

Each group pins one `expectedHash` on all its arms, so `verify` and `compare`
fail when an arm's hash differs. A 64-bit hash can coincide for different
results, so hash agreement alone does not prove equality. Each driver
therefore also has one `#guard`, evaluated during the build, that compares the
unhashed encodings of two arms and requires both to be computed:
- nested clean versus eager at depth 1 with two steps;
- trivial generic versus canonical on `(X² − 2)²`;
- samples midpoint versus infinitesimal at gap 0.

The guards check the routes' encodings, not which route each registration
calls. Each `Compare` registration names its route explicitly in its
definition.

These are fixed functional registrations without a scaling model. The timings
in the records are observations of single fixed inputs and include computing
the encoding. They are not an ablation; the clean/eager, trivial and sample
timing claims remain with the measurements linked from the
[Phase 4 report](../../real-closure-phase4.md).

**Source.** Commit `76a75038c6`, a clean working tree (`git_dirty: false` in
every record). The current drivers differ from that source in one docstring
of `bench/HexRealClosure/SampleMeasurements.lean` and in the `ℚ(ε)` level of
`bench/HexRealClosure/NestedNormalization.lean`, which now uses the
`RationalFn Rat` base ([#12280](https://github.com/kim-em/hex-dev/pull/12280)).
The fixed comparisons build their towers over the rational level (`prepare`),
not over `ℚ(ε)`.

**Commands.** From the repository root, after
`lake build hexrealclosure_nested_normalization hexrealclosure_samples_bench hexrealclosure_trivial_bench`,
with `LEAN_BENCH_HOST=dev-desktop`, a 900-second `timeout`, and each process
pinned to CPU 147 with `taskset -c 147`. The records do not include the CPU
number. `OUT` is a directory outside the repository, so the working tree stays
clean; the exports and outputs were copied here afterwards.

```sh
N=Hex.RealClosure.NestedNormalization.Measure.Compare
S=Hex.RealClosure.SampleMeasurements.Compare.Gap4
T=Hex.RealClosure.TrivialMeasurements.Compare
.lake/build/bin/hexrealclosure_nested_normalization compare $N.Depth1.clean4 $N.Depth1.eager4 --export-file "$OUT/nested-depth1.json"
.lake/build/bin/hexrealclosure_nested_normalization compare $N.Depth2.clean4 $N.Depth2.eager4 --export-file "$OUT/nested-depth2.json"
.lake/build/bin/hexrealclosure_samples_bench compare $S.midpoint $S.dyadic $S.infinitesimal $S.localSigns --export-file "$OUT/samples-gap4.json"
.lake/build/bin/hexrealclosure_trivial_bench compare $T.Multiplicity4.generic $T.Multiplicity4.canonical --export-file "$OUT/trivial-multiplicity4.json"
.lake/build/bin/hexrealclosure_trivial_bench compare $T.Quadratic4.generic $T.Quadratic4.canonical --export-file "$OUT/trivial-quadratic4.json"
```

Standard output is in `<name>.stdout`. Standard error, empty in every run, is
in `<name>.stderr`.

**Results.** Every run exited 0 and printed
`agreement: all functions agree on output`. Every point has status `ok`, and
every arm's `expected_hash_check` is `match`.

| Record | Common hash | Arm medians (5 repeats) |
| --- | --- | --- |
| [nested-depth1](nested-depth1.json) | `0x752e9953970142a2` | clean 223.131 µs, eager 197.347 µs |
| [nested-depth2](nested-depth2.json) | `0xf59a97ffc9d1c3b6` | clean 48.484 ms, eager 15.806 ms |
| [trivial-multiplicity4](trivial-multiplicity4.json) | `0xe4ff9009b8300243` | generic 1.019 ms, canonical 1.132 ms |
| [trivial-quadratic4](trivial-quadratic4.json) | `0x5cf3efaba2272477` | generic 5.911 ms, canonical 1.951 ms |
| [samples-gap4](samples-gap4.json) | `0xc3fa72a04dfa2aa0` | midpoint 660.257 µs, dyadic 1.817 ms, infinitesimal 376.619 µs, localSigns 29.419 µs |

[`hash-probe/`](hash-probe/) holds the combined standard error and standard
output of unpinned `compare` runs on uncommitted sources whose registrations
carried a placeholder expected hash. Each begins with an `expectedHash`
failure and prints the agreement line. The nested, sample and `probe2-*`
trivial runs report the pinned hashes. The `probe-t*` runs hashed the trivial
root list without its `Option` wrapper, so their common hashes differ.
