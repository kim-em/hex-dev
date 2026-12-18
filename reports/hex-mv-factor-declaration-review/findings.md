# HexMvFactor Phase 6 findings

[Phase 6 criteria](../../PLAN/Phase6.md) · [Declaration review](computational.md) · [Zero-reference dispositions](zero-references.md)

## 1. Unreferenced declarations

**Resolved.** The compiled inventory found seven handwritten declarations with no user anywhere in the import set and no use in the benchmark driver, the fixture emitter, the manual or the SPEC. They are deleted. None appears in a public theorem statement.

| Declaration | Why it was dead |
| --- | --- |
| `Eez.liftValid` | Pure wrapper of `liftValidM`; every caller uses the ticked form. |
| `Eez.liftAccepted` | Pure wrapper of `liftAcceptedM`, likewise. |
| `Eez.henselConfig` | A `MvHensel.Config` built from `Config.doublings`; the search passes `cfg.doublings` to `liftAcceptedM` directly. |
| `Eez.tryGrouped` | Pure wrapper of `tryGroupedM`; only `tryRecombineM` calls the ticked form. |
| `Eez.tryProbes` | Pure wrapper of `tryProbesM`; only `tryAcceptedM` calls the ticked form. |
| `Eez.ProbeSearch.orElse` | `Id` form of `ProbeSearch.orElseM`; only the ticked search combines declines. |
| `Point.shellOrder` | Concatenation of randomly ordered materialized shells; the search uses `boundedShellOrderM`. Its only users were its own compiler auxiliaries. |

Everything else with zero named users is retained with a recorded reason (SPEC API, test, conformance or benchmark use, derived instance, `csimp` lemma, structure field). `Kronecker.findSplit` has no caller in code but the manual's Kronecker section embeds its docstring, so it is retained.

## 2. Docstring coverage

**Resolved.** Public declarations are covered by the build-enforced `docBlame` and `docBlameThm` linters in `HexMvFactorTheory/LintTests.lean`. The private helpers and inductive constructors those linters do not reach are now documented: nineteen private theorems in `Irred`, `KronLaws` and `Kronecker`, and the constructors of `EezFailure`, `SplitResult`, `ProbeDecline`, `ProbeSearch`, `InputReject`, `InputSearchReject`, `PointReject` and `Verdict`.

## 3. Degree-one targets

**Resolved.** On `y − z^900` the main-variable rule's degree tie-break selects `z`, and every probe factors a degree-900 univariate image; the compiled `Poly.factorsM` did not finish within 120 s. A target of degree one in some variable `x_j` with content one in `x_j` is irreducible (`s = a · x_j + b` with `a`, `b` coprime), so `splitAt` and `splitAtM` now report it as a single factor before any point search (`linearPrimitive`). `y − z^900` now takes 1 ms. The SPEC records the rule under "2. The main variable". The result is still replayed by `checkDecomp`, and `complete?` still certifies the factor through the `degreeOne` route.

Five guards had used degree-one subjects to reach budget-exhaustion paths, and would now be answered by the exit; their subjects are now `x² + y²` and `x² + 1`, which keep the intended failures.

## 4. Watch items

- **Main-variable tie-break.** `y² − z^900` is not degree one in any variable; it takes 35.0 s and returns both factors, against FLINT's 0.1 ms. Issue #12002 proposes an A/B of the degree tie-break across the whole benchmark.
- **Large univariate images.** `z^900 + 1` compresses to arity one, so its cost is one `ZPoly.factorize`, which does not finish on `x^900 + 1` within 900 s (FLINT: 169 ms). This belongs to HexBerlekampZassenhaus: issue #12003.

## 5. Native computation and Lean-checked irreducibility

**Met.** HexMvFactor contains no `native_decide`, `sorry` or `axiom`, and calls no external process; FLINT and SymPy appear only in the benchmark driver and the oracle script. The compiled inventory's axiom union is `propext`, `Classical.choice` and `Quot.sound`. Every irreducibility claim is a Lean theorem. `checkDecomp` replays only the product and the canonical form, so irreducibility rests on the certificates, in two layers:

- The checkers. A reducibility claim needs nothing further: `checkSplit_sound` and its Mathlib statement `checkSplit_not_irreducible` conclude from `checkSplit g S = true` alone. [Irred.lean:644](../../HexMvFactor/Irred.lean#L644) · [Correspondence.lean:114](../../HexMvFactorTheory/Correspondence.lean#L114) An irreducibility claim also takes, as hypotheses, the irreducibility of each univariate obligation the certificate names: `checkIrred_sound`, `kronDecide_irreducible` (on primitive, nonconstant input) and `checkComplete_sound`, Mathlib-free, and their Mathlib statements `checkIrred_irreducible` and `factorization_spec`. [Irred.lean:627](../../HexMvFactor/Irred.lean#L627) · [Irred.lean:822](../../HexMvFactor/Irred.lean#L822) · [Irred.lean:792](../../HexMvFactor/Irred.lean#L792) · [Correspondence.lean:106](../../HexMvFactorTheory/Correspondence.lean#L106) · [Correspondence.lean:137](../../HexMvFactorTheory/Correspondence.lean#L137)
- The producers discharge those obligations. `factorize_irred` proves every factor returned by `ZPoly.factorize` irreducible, from HexBerlekampZassenhausTheory. With it, `obligations_irred` and `irredCert?_irreducible` cover a produced certificate, `kronDecide_obligations` the Kronecker verdict, and `completeWith_obligations`, `isFactorizationOf_of_complete` and `factorization_spec_of_complete` show that a successful `completeWith` run is a factorization into irreducibles with nothing left for the caller. [Irreducible.lean:34](../../HexMvFactorTheory/Irreducible.lean#L34) · [Irreducible.lean:239](../../HexMvFactorTheory/Irreducible.lean#L239) · [Irreducible.lean:324](../../HexMvFactorTheory/Irreducible.lean#L324) · [Irreducible.lean:287](../../HexMvFactorTheory/Irreducible.lean#L287) · [Irreducible.lean:315](../../HexMvFactorTheory/Irreducible.lean#L315)
