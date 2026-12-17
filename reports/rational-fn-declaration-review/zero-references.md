# Zero-reference declaration dispositions

The compiled inventory ([declaration-use.json](declaration-use.json)) has 298
handwritten declarations in the twelve production modules; 56 have no named
constant-body user in the imported environment. Each is retained with the
disposition and reason below. The eleven declarations deleted by this review
are listed under [Removed](#removed) with their replacements.

The inventory scans every named constant in the import closure listed in the
[README](README.md): both libraries with `HexRationalFnTheory.Tests` (imported
explicitly, since the umbrella no longer does) and the manual chapter, and the
full downstream closure in `libraries.yml` (`HexOrderedFn`,
`HexOrderedFnTheory`, `HexRealClosure`, `HexRealClosureTheory`,
`HexRealCoefficients`) with the OrderedFn test modules and
`HexRealClosureTheory.CoefficientEmbeddingTests`. It does not include the
`bench/` and `conformance/` trees. Named proofs retain references to the
lemmas they use, including non-rfl simp/ext/instance uses; those **are
counted**. Anonymous examples, `#guard`s, `@[csimp]` replacements, lemmas
consumed only by `rfl`/`dsimp` reduction, and instances unfolded during
elaboration leave no named reference. Conversely, a nonzero count can come from
a test and does not by itself establish production use.

Disposition meanings:

- *SPEC-named* / *SPEC-required*: the declaration is named in, or is the
  theorem demanded by, `HexRationalFn/SPEC/hex-rational-fn.md` or
  `HexRationalFnTheory/SPEC/hex-rational-fn-theory.md`.
- *Plan independence*: a `*With_eq` theorem identifying a plan-taking
  operation with the default operation; callers supplying their own `MulPlan`
  rewrite with it. The plan-taking helpers `exactWith`, `commonWith`,
  `cancelWith`, `addCoreWith` and `certifyWith` have no such theorem.
- *Public characterizing API*: characterizes the executed operation (failure
  conditions of checked operations, generator values, closure laws) for
  downstream users; it does not assert a discovered caller.
- *Common-factor independence*: a `*By_eq` theorem identifying an operation
  that takes a lawful common-factor function (`LawfulCommon`) with the planned
  operation.
- *csimp compiler replacement*: consumed by the compiler through
  `@[csimp]`, never by a named constant.

| Declaration | Disposition | Reason | Evidence |
| --- | --- | --- | --- |
| `powWith_eq` | retain: public characterizing API (plan independence) | Gives the plan-independence rewrite that the arithmetic SPEC requires for `powWith`. | [HexRationalFn/Arithmetic.lean:315](../../HexRationalFn/Arithmetic.lean#L315) |
| `subWith_eq` | retain: public characterizing API (plan independence) | Gives the required rewrite from planned subtraction to ordinary subtraction. | [HexRationalFn/Arithmetic.lean:321](../../HexRationalFn/Arithmetic.lean#L321) |
| `divWith_eq` | retain: public characterizing API (plan independence) | Gives the required rewrite from planned division to ordinary division. | [HexRationalFn/Arithmetic.lean:325](../../HexRationalFn/Arithmetic.lean#L325) |
| `instLawfulBEq` | retain: instance | Supplies the `LawfulBEq` instance required by the SPEC’s Boolean equality contract. | [HexRationalFn/Basic.lean:55](../../HexRationalFn/Basic.lean#L55) |
| `ofPoly_eq` | retain: csimp compiler replacement | `@[csimp]` selects the direct unit-denominator implementation for compiled `ofPoly` calls. | [HexRationalFn/Basic.lean:94](../../HexRationalFn/Basic.lean#L94) |
| `instZero_eq` | retain: csimp compiler replacement | `@[csimp]` selects the compiled zero constructor with an empty numerator and direct unit denominator. | [HexRationalFn/Basic.lean:125](../../HexRationalFn/Basic.lean#L125) |
| `instOne_eq` | retain: csimp compiler replacement | `@[csimp]` selects the compiled one constructor that shares the unit polynomial. | [HexRationalFn/Basic.lean:131](../../HexRationalFn/Basic.lean#L131) |
| `den_eq_one` | retain: public characterizing API | Exposes the SPEC’s canonical-zero invariant directly on the stored numerator and denominator. | [HexRationalFn/Basic.lean:179](../../HexRationalFn/Basic.lean#L179) |
| `check_sound` | retain: existing anonymous compiled example | Named by the SPEC and used in the anonymous cancelled-denominator proof. | [HexRationalFnTheory/Tests.lean:71](../../HexRationalFnTheory/Tests.lean#L71) |
| `ofCert?_eq_none` | retain: public characterizing API | Gives the exact failure condition for the public certificate constructor in terms of its checker. | [HexRationalFn/Cert.lean:60](../../HexRationalFn/Cert.lean#L60) |
| `certify_checks` | retain: SPEC-named characterizing API | The SPEC names this guarantee that every generated certificate passes the checker. | [HexRationalFn/Cert.lean:74](../../HexRationalFn/Cert.lean#L74) |
| `derivativeWith_eq` | retain: public characterizing API (plan independence) | Identifies the result of differentiation under any lawful plan with the default derivative. | [HexRationalFn/Derivative.lean:50](../../HexRationalFn/Derivative.lean#L50) |
| `derivative_C` | retain: public characterizing API | States the SPEC-required constant rule directly for the public derivative. | [HexRationalFn/Derivative.lean:118](../../HexRationalFn/Derivative.lean#L118) |
| `derivative_X` | retain: public characterizing API | States the SPEC-required indeterminate rule directly for the public derivative. | [HexRationalFn/Derivative.lean:123](../../HexRationalFn/Derivative.lean#L123) |
| `regular_neg` | retain: rfl characterization | Gives a direct `Iff.rfl` law for regularity under negation, in the same spirit as the precedent’s representation equations. | [HexRationalFn/Eval.lean:95](../../HexRationalFn/Eval.lean#L95) |
| `regular_sub` | retain: public characterizing API | States the required closure of regularity under subtraction without exposing the implementation of subtraction. | [HexRationalFn/Eval.lean:98](../../HexRationalFn/Eval.lean#L98) |
| `eval?_div` | retain: public characterizing API | States the required quotient evaluation rule with the divisor’s nonzero-value hypothesis. | [HexRationalFn/Eval.lean:175](../../HexRationalFn/Eval.lean#L175) |
| `mapCoeffs_div` | retain: public characterizing API | Gives the division law for the public Mathlib-free map, whose interface has no bundled homomorphism. | [HexRationalFn/Map.lean:155](../../HexRationalFn/Map.lean#L155) |
| `liftConstants` | retain: SPEC-named executable API (conformance #guard, bench workload) | Named by the SPEC and exercised by conformance guards and a benchmark workload. | [conformance/HexRationalFn/Conformance.lean:53](../../conformance/HexRationalFn/Conformance.lean#L53) |
| `normalizeWith_one` | retain: SPEC-named characterizing API | The SPEC names this equation for normalization’s denominator-one branch. | [HexRationalFn/Normalize.lean:95](../../HexRationalFn/Normalize.lean#L95) |
| `normalizeWith_eq` | retain: public characterizing API (plan independence) | States the SPEC-required independence of the normalization result from the lawful plan. | [HexRationalFn/Normalize.lean:132](../../HexRationalFn/Normalize.lean#L132) |
| `ofFraction?_eq_none` | retain: public characterizing API | Gives the exact denominator-zero failure condition promised by the constructor’s contract. | [HexRationalFn/Normalize.lean:146](../../HexRationalFn/Normalize.lean#L146) |
| `normalize_mul` | retain: public characterizing API | States the SPEC-required invariance under multiplying both inputs by a common nonzero factor. | [HexRationalFn/Normalize.lean:151](../../HexRationalFn/Normalize.lean#L151) |
| `cancelWith_one` | retain: SPEC-named characterizing API | The SPEC names this equation exposing all three values returned by the denominator-one shortcut. | [HexRationalFn/Normalize.lean:202](../../HexRationalFn/Normalize.lean#L202) |
| `splitWith_eq` | retain: public characterizing API (plan independence) | Identifies the whole planned split with the default split, including both returned components. | [HexRationalFn/Split.lean:129](../../HexRationalFn/Split.lean#L129) |
| `cancelBy_eq` | retain: public characterizing API (common-factor independence) | Identifies cancellation with a lawful supplied common factor with the planned `cancelWith`, as `*With_eq` does for plans. | [HexRationalFn/Rat.lean:159](../../HexRationalFn/Rat.lean#L159) |
| `normalizeBy_eq` | retain: public characterizing API (common-factor independence) | Identifies normalization with a lawful supplied common factor with the planned `normalizeWith`. | [HexRationalFn/Rat.lean:167](../../HexRationalFn/Rat.lean#L167) |
| `ratAdd_csimp` | retain: csimp compiler replacement | `@[csimp]` routes compiled `RationalFn Rat` addition through the modular integer gcd. | [HexRationalFn/Rat.lean:207](../../HexRationalFn/Rat.lean#L207) |
| `ratSub_csimp` | retain: csimp compiler replacement | `@[csimp]` routes compiled `RationalFn Rat` subtraction through the modular integer gcd. | [HexRationalFn/Rat.lean:220](../../HexRationalFn/Rat.lean#L220) |
| `ratMul_csimp` | retain: csimp compiler replacement | `@[csimp]` routes compiled `RationalFn Rat` multiplication through the modular integer gcd. | [HexRationalFn/Rat.lean:233](../../HexRationalFn/Rat.lean#L233) |
| `ratDiv_csimp` | retain: csimp compiler replacement | `@[csimp]` routes compiled `RationalFn Rat` division through the modular integer gcd. | [HexRationalFn/Rat.lean:246](../../HexRationalFn/Rat.lean#L246) |
| `instAddRat` | retain: instance | Selects the `RationalFn Rat` addition for `+`; found by instance resolution. A synthesized instance can appear in a constant body, but this inventory records no named user for this one. | [HexRationalFn/Rat.lean:251](../../HexRationalFn/Rat.lean#L251) |
| `instCommRingRat` | retain: instance | Makes the ring structure of `instFieldRat` the one found for `RationalFn Rat`, so ring-level users get the same arithmetic. | [HexRationalFn/Rat.lean:267](../../HexRationalFn/Rat.lean#L267) |
| `Theory.coreField_eq` | retain: existing anonymous compiled example | Used in anonymous examples for two tower levels and in the OrderedFn test that rewrites between instance paths. | [HexRealClosureTheory/SpecializeNested.lean:1195](../../HexRealClosureTheory/SpecializeNested.lean#L1195) |
| `Theory.algEquiv` | retain: SPEC-named characterizing API | The theory SPEC explicitly requires the bundled algebra equivalence, and the tests inspect its axioms. | [HexRationalFnTheory/Correspondence.lean:269](../../HexRationalFnTheory/Correspondence.lean#L269) |
| `Theory.toRatFunc_neg` | retain: simp characterization API | Gives the theory SPEC’s negation law directly on `toRatFunc`, without unfolding the bundled `equiv`. | [HexRationalFnTheory/Correspondence.lean:273](../../HexRationalFnTheory/Correspondence.lean#L273) |
| `Theory.toRatFunc_sub` | retain: simp characterization API | Gives the theory SPEC’s subtraction law directly on `toRatFunc`, without unfolding the bundled `equiv`. | [HexRationalFnTheory/Correspondence.lean:276](../../HexRationalFnTheory/Correspondence.lean#L276) |
| `Theory.inv?_eq_none` | retain: public characterizing API | Characterizes checked-inverse failure by zero in the Mathlib fraction field, as required by the theory SPEC. | [HexRationalFnTheory/Correspondence.lean:287](../../HexRationalFnTheory/Correspondence.lean#L287) |
| `Theory.div?_eq_none` | retain: public characterizing API | Characterizes checked-division failure by zero of the interpreted divisor, as required by the theory SPEC. | [HexRationalFnTheory/Correspondence.lean:295](../../HexRationalFnTheory/Correspondence.lean#L295) |
| `Theory.inv?_eq_some` | retain: public characterizing API | Characterizes the interpreted success value of the checked inverse. | [HexRationalFnTheory/Correspondence.lean:303](../../HexRationalFnTheory/Correspondence.lean#L303) |
| `Theory.div?_eq_some` | retain: public characterizing API | Characterizes the interpreted success value of the checked quotient. | [HexRationalFnTheory/Correspondence.lean:308](../../HexRationalFnTheory/Correspondence.lean#L308) |
| `Theory.toRatFunc_pow` | retain: existing anonymous compiled example | The cited anonymous example calls it directly for natural powers. | [HexRationalFnTheory/Tests.lean:26](../../HexRationalFnTheory/Tests.lean#L26) |
| `Theory.derivative_spec` | retain: SPEC-required characterizing API | States the explicit quotient rule in the Mathlib fraction field required by the theory SPEC. | [HexRationalFnTheory/Correspondence.lean:317](../../HexRationalFnTheory/Correspondence.lean#L317) |
| `Theory.derivative_add` | retain: SPEC-required characterizing API | States the required additivity law after interpretation. | [HexRationalFnTheory/Correspondence.lean:327](../../HexRationalFnTheory/Correspondence.lean#L327) |
| `Theory.derivative_mul` | retain: SPEC-required characterizing API | States the required Leibniz rule after interpretation. | [HexRationalFnTheory/Correspondence.lean:333](../../HexRationalFnTheory/Correspondence.lean#L333) |
| `Theory.split_spec` | retain: SPEC-required characterizing API | Characterizes the computed split as the sum of a polynomial and a proper fraction under interpretation. | [HexRationalFnTheory/Correspondence.lean:340](../../HexRationalFnTheory/Correspondence.lean#L340) |
| `Theory.toPoly?_eq_some` | retain: public characterizing API | Characterizes successful polynomial recognition by equality with the embedded polynomial. | [HexRationalFnTheory/Correspondence.lean:348](../../HexRationalFnTheory/Correspondence.lean#L348) |
| `Theory.normalize_spec` | retain: SPEC-named characterizing API | The theory SPEC names it as the headline theorem for the quotient and its canonical components. | [HexRationalFnTheory/Correspondence.lean:354](../../HexRationalFnTheory/Correspondence.lean#L354) |
| `Theory.normalizeWith_spec` | retain: public characterizing API | Gives the same headline guarantee for arbitrary lawful plans, as the theory SPEC requires. | [HexRationalFnTheory/Correspondence.lean:362](../../HexRationalFnTheory/Correspondence.lean#L362) |
| `Theory.coeffMap_eq_mapHom` | retain: SPEC-named characterizing API; existing anonymous compiled example | The theory SPEC names this identification of the executable map with the bundled homomorphism; a test example applies it. | [HexRationalFnTheory/Tests.lean:79](../../HexRationalFnTheory/Tests.lean#L79) |
| `Theory.mapHom_injective` | retain: SPEC-required characterizing API | The theory SPEC requires injectivity of coefficient transport; it is the only injectivity statement, covering coeffMap through coeffMap_eq_mapHom. | [HexRationalFnTheory/Correspondence.lean:448](../../HexRationalFnTheory/Correspondence.lean#L448) |
| `Theory.mapHom_id` | retain: SPEC-required characterizing API | Proves the theory SPEC’s identity law for coefficient transport. | [HexRationalFnTheory/Correspondence.lean:457](../../HexRationalFnTheory/Correspondence.lean#L457) |
| `Theory.mapHom_comp` | retain: SPEC-required characterizing API | Proves the theory SPEC’s composition law for successive coefficient embeddings. | [HexRationalFnTheory/Correspondence.lean:473](../../HexRationalFnTheory/Correspondence.lean#L473) |
| `Theory.eval?_eq_some` | retain: SPEC-named characterizing API | The theory SPEC names the exact success condition, including canonical-denominator nonvanishing. | [HexRationalFnTheory/Eval.lean:27](../../HexRationalFnTheory/Eval.lean#L27) |
| `Theory.eval_eq_zero_of_none` | retain: existing anonymous compiled example | The pole example uses it to prove that Mathlib’s total evaluation returns zero. | [HexRationalFnTheory/Tests.lean:47](../../HexRationalFnTheory/Tests.lean#L47) |
| `Theory.eval?_normalize` | retain: public characterizing API | Gives the theory SPEC’s raw-presentation evaluation rule with the original denominator’s nonvanishing hypothesis. | [HexRationalFnTheory/Eval.lean:47](../../HexRationalFnTheory/Eval.lean#L47) |

## Removed

Removing `coeffMap_injective`, `coeffMap_C` and `coeffMap_X` left
`mapHom_injective` and `coeffMap_eq_mapHom` without named users; both are
retained above as SPEC-required.

| Declaration | Replacement at former call sites |
| --- | --- |
| `inv_ne_zero` (HexRationalFn/Normalize) | `fun hz => leadingCoeff_ne_zero h (Lean.Grind.Field.inv_eq_zero_iff.mp hz)` in `inv` and, bound once, in `normalizeWith`. |
| `exact_remainder` (HexRationalFn/Normalize) | No call site; `exact_spec` already proves reconstruction from `mod_eq_zero_of_dvd`. |
| `eval_ne_zero_of_dvd` (HexRationalFn/Eval) | Inlined into its only caller, `Represents.regular`. |
| `remainder_bound` (HexRationalFn/Split) | `DensePoly.divModWith_size_lt` in `splitWith_spec` and `split_unique`. |
| `Theory.monic_den` | No call site; follows from `den_toRatFunc` and `RatFunc.monic_denom`. |
| `Theory.coeff_zero_iff` | `fun _ => _root_.map_eq_zero f` in `toPolynomial_map`, `coeffMap`, and three uses in `HexOrderedFnTheory/Infinitesimal.lean`. |
| `Theory.coeffMap_injective` | No call site; `mapHom_injective` with `coeffMap_eq_mapHom`. |
| `Theory.coeffMap_add` | No call site; `coeffMap_eq_mapHom` with `map_add`. |
| `Theory.coeffMap_mul` | No call site; `coeffMap_eq_mapHom` with `map_mul`. |
| `Theory.coeffMap_C` | No call site; `coeffMap_eq_mapHom` with `mapHom_C`. |
| `Theory.coeffMap_X` | No call site; `coeffMap_eq_mapHom` with `mapHom_X`. |
