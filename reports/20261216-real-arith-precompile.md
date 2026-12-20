# Precompiling HexCoverings, HexCAD, HexRank and HexRealClosure

These four libraries set `precompileModules` and bind no `@[extern]`, so the
flag is either a speed claim or required for the build. Every downstream user
compiles and links their native code once, on their first build.

Measured on 2026-12-16 at f6f700dc6 on the shared build host (AMD EPYC 9R14).
Each library has its own off arm: one checkout per library, identical to
the on arm except that the `precompileModules := true` line is removed from
that library's `lean_lib` block. Before timing, every arm built the timed
modules and their imports with `lake build`. HexRank's off arm could not (see
below). A run deletes the workload module's `.olean`/`.ilean`/`.c` outputs and times
`taskset -c <cpu> lake build +<Module>`, which re-elaborates that module
alone. It does not run the module's `main`. Each run was pinned with
`taskset` to the single core leased for the job. The on/off pairs for each
module ran adjacently, AB in odd trials and BA in even ones, over four trials.
Three trials were scheduled first. The fourth, a BA block, was added afterwards
to make the count of AB and BA blocks even. It did not change any conclusion.
Every completed run is listed. Times are whole `lake build` wall-clock
seconds, Lake startup included.

## HexRank: required

Without the flag the build of `HexRank.Kernel` itself fails:

```
error: HexRank/Kernel.lean:454:0: Could not find native implementation of external declaration 'Hex.Matrix.ofFn._redArg' (symbols 'lp_Hex_Hex_Matrix_ofFn___redArg___boxed' or 'lp_Hex_Hex_Matrix_ofFn___redArg').
error: HexRank/Kernel.lean:455:0: (same)
```

Lines 454–455 are the library's `#guard`s that run `rankWitness` and
`checkRankList` on a `3 × 4` example. No timing comparison exists, because
the off arm does not build.

## HexCoverings and HexCAD: faster with the flag

| library | workload module | on (s) | off (s) | off / on (medians) |
|---|---|---|---|---|
| HexCoverings | `HexCoveringsTheory.TacticTests` (`nra`) | 52.4, 59.2, 58.1, 54.4 | 103.1, 115.5, 112.0, 105.3 | 1.93 |
| HexCoverings | `HexCoverings.Conformance` | 7.6, 8.0, 7.9, 7.4 | 15.3, 15.4, 16.3, 14.3 | 1.98 |
| HexCAD | `HexCADTheory.TacticTests` (`cad`) | 40.9, 40.9, 43.8, 38.8 | 59.5, 60.3, 58.6, 54.3 | 1.44 |
| HexCAD | `HexCAD.Conformance` | 14.5, 14.6, 14.6, 14.1 | 30.8, 29.9, 31.0, 29.1 | 2.09 |

The HexCAD off arm keeps HexCoverings precompiled, so the difference in the
`cad` rows comes from HexCAD's own modules running interpreted. The rows still
time the whole workload, HexCoverings' compiled part included.

## HexRealClosure: required

With the flag removed, the library itself builds. Two conformance driver
modules re-elaborate in about the same time. Their checks sit in `main`, which
these runs do not execute, so these rows time elaboration only:

| workload module | on (s) | off (s) | off / on (medians) |
|---|---|---|---|
| `HexRealClosure.SampleConformance` | 3.9, 3.7, 3.7, 3.5 | 3.9, 3.4, 3.5, 3.3 | 0.92 |
| `HexRealClosure.IsolationConformance` | 10.5, 10.5, 10.7, 10.2 | 10.3, 10.1, 9.8, 9.9 | 0.95 |

The flag is needed by the `HexRealClosureTests` library, whose modules import
modules from `HexRealClosure` and evaluate them with `#guard` and `#eval`. In the off arm,
`lake build HexRealClosureTests HexRealClosureTheoryTests` fails in 17 modules:

- `ValueSignsTests`, `PackingTests` and `BaseHistoryTests` fail with
  interpreter errors, for example `Could not find native implementation of
  external declaration 'Hex.RealClosure.BaseContext.Catalog.construct?'` and
  `IR of declaration 'Hex.SignDet.ValueCodec.rat' not available`.
- `TowerEnlargeOrderTests`, `LocalSampleTests`, `TowerRootsTests`,
  `RootCollectionTests`, `SampleTests`, `ExplorationTests`, `TrivialTests`,
  `RootFactorsTests`, `RootOrderTests`, `ReconciledGatherTests`,
  `ReconciledBaseTests`, `SharedBaseTests`, `LiveContextTests` and
  `LiveRequestTests` abort Lean (exit code 134) with the same uncaught
  exception, naming for example `Hex.RealClosure.Tower.Context.equal`,
  `Hex.RealClosure.BaseContext.rational`, `Hex.SignDet.leafRows` and
  `Hex.signVar`.

The on arm builds both libraries.
