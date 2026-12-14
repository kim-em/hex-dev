# Floating-point seeding

The measurements behind
[hex-roots-performance.md § Floating-point seeding](../../hex-roots-performance.md#floating-point-seeding).

`paired.json` holds two adjacent rounds, the first ordered A/B and the second
B/A, pinned to one leased CPU. A is the integer-scaled Taylor branch and B adds
this change. Each polynomial row is one `ZPoly.isolateComplexRoots?` call to
`separationDepth`, in ms. `fixed` rows are medians of the declared repeats of
the fixed registrations in `hexroots_bench`, `hexnumberfield_bench`,
`hexrealalgebraic_bench`, `hexrealclosure_bench` and `hexcad_bench` (`null`
marks a registration that needs an external oracle). `fixed_rerun` is the one
unchanged rerun of the registrations whose first result was inconclusive or
slower. `depth_vs_fixed31` compares `Seed.depth` with the fixed depth 31 on the
seeded run alone, in one binary.
