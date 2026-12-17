# Modified `r₀` diagnostic outside the Phase-4 tower and decision D-D

**Measured.** The five-stage tower driver with `r₀` replaced by
`(X² − 2)((X − ε)² − 3)`, whose roots `ε − √3`, `−√2`, `√2`, `ε + √3` have
distinct standard parts. `r₁`–`r₄` use the driver's polynomial formulas
(with 3 and 2 for `π` and `e`), evaluated at this diagnostic's preceding
roots; `r₃` and `r₄` were not reached. This is not the Phase-4 tower.

**Declaration.** [declaration.md](declaration.md) is the verbatim
declaration written before the runs. This README corrects it in two places.
First, `r₁`–`r₄` are the driver's polynomial formulas evaluated at this
diagnostic's roots, not "exactly the tower's stage polynomials". Second, its
separation argument holds as follows. In the complexification of the real
closure, finite coefficients and a non-infinitesimal leading coefficient give
a finite Cauchy bound. The multiplicity of a root of the standard-part
polynomial is the sum of the multiplicities of all roots specializing to it,
so a simple standard-part root has exactly one lift, which is real when the
standard-part root is real; a squarefree standard-part polynomial therefore
separates the roots. For `r₀` and `r₁` the standard-part polynomials
`(X² − 2)(X² − 3)` and `8X² + 16·st(r₀)` are exactly squarefree. For
`r₂`–`r₄`, [sep.py](sep.py) gives uncertified NumPy roots, so the
declaration's squarefreeness and least-root conclusions for those stages are
unverified.

**Command.** [run-diagnostic.sh](run-diagnostic.sh), clean then eager, one
run each, 1800 s cap each, one leased CPU, built from
[instrumentation-diagnostic.patch](instrumentation-diagnostic.patch) against
`a3631743541c4e289ffb20101001c12322d4b755`: the timers of the
[attribution](../attribution/README.md) without the BKR probe, plus counters
for each `Context.signPoly` path. A `ci_local` build job ran on the host's
unleased build cores during part of the clean arm.

**Result.** Raw counters: [clean.stderr](clean.stderr),
[eager.stderr](eager.stderr). Labels `name@k` mean `k` enclosing
`signPoly` calls; in tags `degD.rc(some C)`, `D` is the degree of the
context's defining polynomial and `C` the number of its roots inside the
descriptor interval. Snapshot labels `snapN` give the integer
monotonic-clock second.
`r₂` figures are cumulative since the `r2-pre` dump, at each arm's final
retained snapshot, and count completed calls.

| | clean | eager |
| --- | --- | --- |
| `r₀` stage duration | 0.047 s | 0.046 s |
| `r₁` stage duration | 3.90 s | 0.31 s |
| `r₂` | completion not logged; no completed Yun timer | completion not logged; no completed Yun timer |
| Descriptor interval root count, `r₀` / `r₁` | 1 / 1 | 1 / 1 |
| Completed `signPoly` BKR fallbacks logged | 0 | 0 |
| `PROF r1` counter window, `r₀` sign paths (constant / interval test / count-one Sturm–Tarski) | 867 / 81 / 7 | 867 / 81 / 7 |
| `r₂`, count-one Sturm–Tarski sign queries at `r₀`, `@1` + `@2` | 80 + 94 | 103 + 183 |
| `r₂`, their inclusive time, `@1` + `@2` | 44.9 s + 165.5 s | 129.2 s + 1245.6 s |
| Last snapshot after the first, from the labels | about 438 s | about 1754 s |

The stage outputs list four real roots at `r₀` and two at `r₁`; each
selected descriptor interval at `r₀` and `r₁` contains one root. The arms' `r₀` and `r₁`
`STAGE` payloads (counts, multiplicities, Thom signs, endpoints) are
identical. The two arms' `r₂` totals cover different observation windows.

For an unpaired comparison (different inputs, instrumentation and runs), the archived `r₀` gives `r₁` stage durations of 6.86 s
clean and 3.56 s eager ([capture](../README.md)), two roots inside the `r₀` descriptor interval, 7
completed BKR calls in the eager `r₁` dump and 142 at the final retained
`r₂` snapshot of the 1800 s eager run ([attribution](../attribution/README.md)).

**Disposition.** Diagnostic only. With separated `r₀` roots no BKR
fallback is logged, and both diagnostic arms recorded shorter `r₁` stage
durations than their counterparts in the archived capture; the modified root
changes the downstream inputs, so this does not isolate the effect of
avoiding BKR. Neither arm completes `r₂`. In the eager arm's final snapshot
the largest inclusive total among the timed `signPoly` branches is the
count-one Sturm–Tarski query at `r₀` with two enclosing sign queries. The final
retained clean snapshot is about 438 s after the first; the counters do not
identify the work after that snapshot.

**Clean-arm follow-up.** [stall/README.md](stall/README.md) adds an open-timer
stack in separate clean reruns; the work after this run's final snapshot
remains unidentified. In a 900 s rerun a single `r₀` product inside an `r₁`
interval-sign test is still open at the last stack sample, 401 s after it
started. In a separate capture of a product with matching size summaries, both operands are the same stored value, of
degree 10 in `r₀`'s variable; the clean arm permits this degree. Its `ℚ(ε)`
coefficients are reduced, share a denominator of `ε`-degree 30 and reach
119 bits.

A prototype product that clears denominators and normalizes each output
coefficient once still leaves `r₂` incomplete at a 900 s cap. On the captured
operands, the prototype's cleared products and sums take 0.17 s, and one of its
21 full normalizations, each against a coprime denominator, takes 168 s. The
production product's internal split was not timed. These runs used `DESCGCD=0`
(no run-time gcd check in the operand-size describer).
