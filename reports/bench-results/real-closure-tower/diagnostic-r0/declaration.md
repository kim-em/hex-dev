# DIAGNOSTIC ONLY — NOT D-D-faithful

> Pre-run declaration, kept verbatim except for the dated note at the end.
> `diag/sep.py` is [sep.py](sep.py) in this folder. Its numerical roots do not
> certify the squarefreeness and least-root statements for `r₂`–`r₄`; see the
> corrections in [README.md](README.md).

Declared 2026-12-16T15:57:40Z, before any run of this variant. One run per arm (clean, eager),
1800 s cap each, one leased CPU, same scratch timers as the r2 attribution.

## Modified r0

P0'(X) = (X² − 2)((X − ε)² − 3) = X⁴ − 2εX³ + (ε² − 5)X² + 4εX + (6 − 2ε²),
ascending coefficients [6 − 2ε², 4ε, ε² − 5, −2ε, 1].
Roots: −√3 + ε < −√2 < √2 < √3 + ε. Least real root: ε − √3.

Archived r0 for contrast: (X² − 2)((X − ε)² − 2), roots −√2, ε − √2, √2, ε + √2.

## Separation argument

For a polynomial over ℚ(ε)(r0)… whose coefficients are finite with a
non-infinitesimal leading coefficient, its roots are infinitesimally close to the
roots of the standard-part polynomial st(p), and each simple root of st(p)
corresponds to exactly one root of p. So if st(p) is squarefree, distinct roots
of p have distinct standard parts and no two are infinitesimally close.

- r0: st(P0') = (X² − 2)(X² − 3), squarefree; real roots ±√2, ±√3 (minimum
  pairwise root distance 0.318). Archived: st = (X² − 2)², not squarefree.
- r1 (archive): leading coefficient 2ε⁴ − 8ε² + 8, standard part 8;
  st = 8X² + 16·st(r0) with st(r0) = −√3, roots ±(2√3)^(1/2) ≈ ±1.861; least
  st(r1) ≈ −1.861.
- r2 (archive): X⁴ + 3X³ + r1X² − 1; st roots −3.547, 0.847, −0.150 ± 0.557i
  (minimum pairwise distance 1.11); least st(r2) ≈ −3.547.
- r3 (archive with π → 3): X⁵ + r1X³ + 3r2X² − 3; st roots 2.509,
  −1.282 ± 1.628i, 0.028 ± 0.527i (minimum distance 1.05).
- r4 (archive with e → 2): 8X⁵ + r3X⁴ + 2X² + X − 7; st roots 0.845,
  −0.880 ± 0.536i, 0.301 ± 0.941i (minimum distance 1.07).

All st(p) are squarefree (numerical roots, diag/sep.py; separations far above
floating-point error), so no stage has infinitesimally close roots, and the least
real root at each stage is the root with least standard part.

## Same shape otherwise

r1..r4 are exactly the tower's stage polynomials (archive r1, r2; r3, r4 with
π → 3, e → 2 as in the D-D tower). r0 has the same degree 4 with ε entering the
same way (one factor shifted by ε); only the constant 2 → 3 in the shifted factor
changes. Least real root at every stage, one positive infinitesimal ε.
This variant changes an archived stage polynomial, so it is NOT D-D-faithful
("keeps its five stage polynomials"); it is a diagnostic only.
- 2026-12-16T16:07:06Z: a separate ci_local job (build pool cores, not leased) started on the same host while this diagnostic ran on its leased core.
