# Zero-reference declaration dispositions

The compiled inventory ([declaration-use.json](declaration-use.json)) has 276
handwritten declarations in the eleven production modules; 53 have no named
constant-body user in the imported environment. Each has a disposition below.
No removal candidate was identified.

The inventory scans every named constant in the import closure listed in the
[README](README.md): both libraries with the companion tests and manual
chapter, and the full downstream closure in `libraries.yml` (`HexOrderedFn`,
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
  `HexRationalFnTheory/SPEC/hex-rational-fn-theory.md` (for example the
  SPEC's "both divisions have zero remainder", "additivity and the Leibniz
  rule", "injectivity ... identity and composition").
- *Plan independence*: each `*With plan` operation has a `*With_eq` theorem
  identifying it with the default operation; callers supplying their own
  `MulPlan` rewrite with it. The five without a current named user complete
  that uniform API.
- *Public characterizing API*: characterizes the executed operation (failure
  conditions of checked operations, generator values, closure laws) for
  downstream users; it does not assert a discovered caller.
- *csimp compiler replacement*: consumed by the compiler through
  `@[csimp]`, never by a named constant.

| Declaration | Disposition | Evidence |
| --- | --- | --- |
| `powWith_eq` | retain: public characterizing API (plan independence) | [HexRationalFn/Arithmetic.lean:314](../../HexRationalFn/Arithmetic.lean#L314) |
| `subWith_eq` | retain: public characterizing API (plan independence) | [HexRationalFn/Arithmetic.lean:320](../../HexRationalFn/Arithmetic.lean#L320) |
| `divWith_eq` | retain: public characterizing API (plan independence) | [HexRationalFn/Arithmetic.lean:324](../../HexRationalFn/Arithmetic.lean#L324) |
| `instLawfulBEq` | retain: instance | [HexRationalFn/Basic.lean:50](../../HexRationalFn/Basic.lean#L50) |
| `ofPoly_eq` | retain: csimp compiler replacement | [HexRationalFn/Basic.lean:89](../../HexRationalFn/Basic.lean#L89) |
| `instZero_eq` | retain: csimp compiler replacement | [HexRationalFn/Basic.lean:120](../../HexRationalFn/Basic.lean#L120) |
| `instOne_eq` | retain: csimp compiler replacement | [HexRationalFn/Basic.lean:126](../../HexRationalFn/Basic.lean#L126) |
| `den_eq_one` | retain: public characterizing API | [HexRationalFn/Basic.lean:174](../../HexRationalFn/Basic.lean#L174) |
| `check_sound` | retain: existing anonymous compiled example | [HexRationalFnTheory/Tests.lean:70](../../HexRationalFnTheory/Tests.lean#L70) |
| `ofCert?_eq_none` | retain: public characterizing API | [HexRationalFn/Cert.lean:60](../../HexRationalFn/Cert.lean#L60) |
| `certify_checks` | retain: SPEC-named characterizing API | [HexRationalFn/Cert.lean:74](../../HexRationalFn/Cert.lean#L74) |
| `derivativeWith_eq` | retain: public characterizing API (plan independence) | [HexRationalFn/Derivative.lean:50](../../HexRationalFn/Derivative.lean#L50) |
| `derivative_C` | retain: public characterizing API | [HexRationalFn/Derivative.lean:116](../../HexRationalFn/Derivative.lean#L116) |
| `derivative_X` | retain: public characterizing API | [HexRationalFn/Derivative.lean:121](../../HexRationalFn/Derivative.lean#L121) |
| `regular_neg` | retain: rfl characterization | [HexRationalFn/Eval.lean:100](../../HexRationalFn/Eval.lean#L100) |
| `regular_sub` | retain: public characterizing API | [HexRationalFn/Eval.lean:103](../../HexRationalFn/Eval.lean#L103) |
| `eval?_div` | retain: public characterizing API | [HexRationalFn/Eval.lean:180](../../HexRationalFn/Eval.lean#L180) |
| `mapCoeffs_div` | retain: public characterizing API | [HexRationalFn/Map.lean:149](../../HexRationalFn/Map.lean#L149) |
| `liftConstants` | retain: SPEC-named executable API (conformance #guard, bench workload) | [conformance/HexRationalFn/Conformance.lean:53](../../conformance/HexRationalFn/Conformance.lean#L53) |
| `exact_remainder` | retain: SPEC-required characterizing API | [HexRationalFn/Normalize.lean:52](../../HexRationalFn/Normalize.lean#L52) |
| `normalizeWith_one` | retain: SPEC-named characterizing API | [HexRationalFn/Normalize.lean:108](../../HexRationalFn/Normalize.lean#L108) |
| `normalizeWith_eq` | retain: public characterizing API (plan independence) | [HexRationalFn/Normalize.lean:145](../../HexRationalFn/Normalize.lean#L145) |
| `ofFraction?_eq_none` | retain: public characterizing API | [HexRationalFn/Normalize.lean:159](../../HexRationalFn/Normalize.lean#L159) |
| `normalize_mul` | retain: public characterizing API | [HexRationalFn/Normalize.lean:164](../../HexRationalFn/Normalize.lean#L164) |
| `cancelWith_one` | retain: SPEC-named characterizing API | [HexRationalFn/Normalize.lean:215](../../HexRationalFn/Normalize.lean#L215) |
| `splitWith_eq` | retain: public characterizing API (plan independence) | [HexRationalFn/Split.lean:131](../../HexRationalFn/Split.lean#L131) |
| `Theory.coreField_eq` | retain: existing anonymous compiled example | [HexRealClosureTheory/SpecializeNested.lean:1184](../../HexRealClosureTheory/SpecializeNested.lean#L1184) |
| `Theory.monic_den` | retain: public characterizing API | [HexRationalFnTheory/Correspondence.lean:146](../../HexRationalFnTheory/Correspondence.lean#L146) |
| `Theory.algEquiv` | retain: SPEC-named characterizing API | [HexRationalFnTheory/Correspondence.lean:271](../../HexRationalFnTheory/Correspondence.lean#L271) |
| `Theory.toRatFunc_neg` | retain: simp characterization API | [HexRationalFnTheory/Correspondence.lean:275](../../HexRationalFnTheory/Correspondence.lean#L275) |
| `Theory.toRatFunc_sub` | retain: simp characterization API | [HexRationalFnTheory/Correspondence.lean:278](../../HexRationalFnTheory/Correspondence.lean#L278) |
| `Theory.inv?_eq_none` | retain: public characterizing API | [HexRationalFnTheory/Correspondence.lean:289](../../HexRationalFnTheory/Correspondence.lean#L289) |
| `Theory.div?_eq_none` | retain: public characterizing API | [HexRationalFnTheory/Correspondence.lean:297](../../HexRationalFnTheory/Correspondence.lean#L297) |
| `Theory.inv?_eq_some` | retain: public characterizing API | [HexRationalFnTheory/Correspondence.lean:305](../../HexRationalFnTheory/Correspondence.lean#L305) |
| `Theory.div?_eq_some` | retain: public characterizing API | [HexRationalFnTheory/Correspondence.lean:310](../../HexRationalFnTheory/Correspondence.lean#L310) |
| `Theory.toRatFunc_pow` | retain: existing anonymous compiled example | [HexRationalFnTheory/Tests.lean:25](../../HexRationalFnTheory/Tests.lean#L25) |
| `Theory.derivative_spec` | retain: SPEC-required characterizing API | [HexRationalFnTheory/Correspondence.lean:319](../../HexRationalFnTheory/Correspondence.lean#L319) |
| `Theory.derivative_add` | retain: SPEC-required characterizing API | [HexRationalFnTheory/Correspondence.lean:329](../../HexRationalFnTheory/Correspondence.lean#L329) |
| `Theory.derivative_mul` | retain: SPEC-required characterizing API | [HexRationalFnTheory/Correspondence.lean:335](../../HexRationalFnTheory/Correspondence.lean#L335) |
| `Theory.split_spec` | retain: SPEC-named characterizing API | [HexRationalFnTheory/Correspondence.lean:342](../../HexRationalFnTheory/Correspondence.lean#L342) |
| `Theory.toPoly?_eq_some` | retain: public characterizing API | [HexRationalFnTheory/Correspondence.lean:350](../../HexRationalFnTheory/Correspondence.lean#L350) |
| `Theory.normalize_spec` | retain: SPEC-named characterizing API | [HexRationalFnTheory/Correspondence.lean:356](../../HexRationalFnTheory/Correspondence.lean#L356) |
| `Theory.normalizeWith_spec` | retain: public characterizing API | [HexRationalFnTheory/Correspondence.lean:364](../../HexRationalFnTheory/Correspondence.lean#L364) |
| `Theory.coeffMap_injective` | retain: SPEC-required characterizing API | [HexRationalFnTheory/Correspondence.lean:466](../../HexRationalFnTheory/Correspondence.lean#L466) |
| `Theory.mapHom_id` | retain: SPEC-required characterizing API | [HexRationalFnTheory/Correspondence.lean:473](../../HexRationalFnTheory/Correspondence.lean#L473) |
| `Theory.mapHom_comp` | retain: SPEC-required characterizing API | [HexRationalFnTheory/Correspondence.lean:489](../../HexRationalFnTheory/Correspondence.lean#L489) |
| `Theory.coeffMap_add` | retain: simp characterization API | [HexRationalFnTheory/Correspondence.lean:509](../../HexRationalFnTheory/Correspondence.lean#L509) |
| `Theory.coeffMap_mul` | retain: simp characterization API | [HexRationalFnTheory/Correspondence.lean:514](../../HexRationalFnTheory/Correspondence.lean#L514) |
| `Theory.coeffMap_C` | retain: simp characterization API | [HexRationalFnTheory/Correspondence.lean:545](../../HexRationalFnTheory/Correspondence.lean#L545) |
| `Theory.coeffMap_X` | retain: simp characterization API | [HexRationalFnTheory/Correspondence.lean:551](../../HexRationalFnTheory/Correspondence.lean#L551) |
| `Theory.eval?_eq_some` | retain: SPEC-named characterizing API | [HexRationalFnTheory/Eval.lean:27](../../HexRationalFnTheory/Eval.lean#L27) |
| `Theory.eval_eq_zero_of_none` | retain: existing anonymous compiled example | [HexRationalFnTheory/Tests.lean:46](../../HexRationalFnTheory/Tests.lean#L46) |
| `Theory.eval?_normalize` | retain: public characterizing API | [HexRationalFnTheory/Eval.lean:47](../../HexRationalFnTheory/Eval.lean#L47) |
