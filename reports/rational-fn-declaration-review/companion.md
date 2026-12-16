# RationalFn companion declaration review

Scope: the two production modules of `HexRationalFnTheory`
(`Correspondence`, `Eval`) with the module hashes in [manifest.json](manifest.json).
`HexRationalFnTheory/Tests.lean` is a test module and is used here only as
evidence of anonymous examples. The rows cover all 63 handwritten declarations
(Correspondence 58, Eval 5), including the two named instances and one private
helper. All
are stated over an arbitrary Mathlib `[Field K] [DecidableEq K]` (and
`[Field L]`, `[Field M]` for coefficient maps). No semantic construction is
executable-relevant except `fromRatFunc`, `coeffMap` and `mapHom`, which are
documented as running the executable canonical-pair operations.

## Correspondence

| Declaration | API and proof assessment |
| --- | --- |
| `field` | Mathlib `Field` built by `Field.ofMinimalAxioms` from the computational laws, with every data field (`sub`, `div`, `nsmul`, `zsmul`, `npow`, `zpow`, casts) set to the executable definition, so no instance path changes runtime operations. Tests check the `nsmul`/`zsmul` paths by `rfl`. |
| `ratField_eq` | The Mathlib-derived `Lean.Grind.Field ℚ` is the core instance; needed so towers over `ℚ` built through either path agree. |
| `coreField_eq` | rfl: `Field.toGrindField` on `RationalFn K` is `RationalFn.instField`. Characterizes the instance diamond for successive extensions. |
| `embed` | Dense polynomial into `RatFunc K` through `HexPolyTheory.toPolynomial`. |
| `embed_zero`, `embed_one`, `embed_add`, `embed_mul` | Simp ring-map laws. |
| `embed_injective`, `embed_ne_zero` | Injectivity and nonvanishing; supply the denominator premises of `div_eq_div_iff`. |
| `toRatFunc` | Interprets the stored pair, not an alternative presentation. |
| `toRatFunc_eq` | Interpretation through any presentation with nonzero denominator. |
| `toRatFunc_injective` | Equal interpretations give equal stored pairs; SPEC-named. |
| `fromRatFunc` | Builds the canonical pair from Mathlib's `num`/`denom`, using Mathlib's coprimality, not a gcd computation. |
| `to_from`, `from_to` | The two inverse laws. |
| `num_toRatFunc`, `den_toRatFunc` | The stored components are exactly Mathlib's canonical numerator and monic denominator. This is the strongest form of the correspondence. |
| `toRatFunc_ofPoly`, `toRatFunc_C`, `toRatFunc_X` | Interpretation on polynomials, constants and the indeterminate. |
| `toRatFunc_add`, `toRatFunc_mul` | Proved from the executable `add_spec`/`mul_spec`, so they characterize the executed cancellation algorithms. |
| `equiv` | `RationalFn K ≃+* RatFunc K`; SPEC-named. |
| `toRatFunc_zero`, `toRatFunc_one`, `toRatFunc_neg`, `toRatFunc_sub`, `toRatFunc_inv`, `toRatFunc_div`, `toRatFunc_pow` | Remaining operations derived from `equiv`; simp normal forms. |
| `constantHom` | Executable `C` as a ring homomorphism. |
| `algebra` | `Algebra K (RationalFn K)` through `constantHom`. |
| `algEquiv` | `equiv` as a `K`-algebra equivalence; SPEC-named. |
| `inv?_eq_none`, `div?_eq_none`, `inv?_eq_some`, `div?_eq_some` | The checked operations reject exactly the mathematical zero and otherwise return the mathematical inverse/quotient. |
| `derivative_spec` | The derivative is Mathlib's quotient-rule fraction of embedded polynomial derivatives. |
| `derivative_add`, `derivative_mul` | Additivity and Leibniz rule under interpretation. |
| `split_spec` | Polynomial-part decomposition in `RatFunc K`; SPEC-required. |
| `toPoly?_eq_some` | Polynomial recognition is exactly membership in the polynomial image. |
| `normalize_spec`, `normalizeWith_spec` | Headline normalization theorems: the value is `p/q` and the components are Mathlib's canonical `num`/`denom`, for the default and any lawful plan. |
| `check_sound` | Accepted certificates give the same value and components without replaying a search. |
| `map_nonzero` | Polynomial map along a field embedding preserves non-zero-divisors; the side condition of `RatFunc.mapRingHom`. |
| `toPolynomial_map` (private) | Dense-polynomial transport agrees with `Polynomial.map`; used by `toRatFunc_coeffMap`. |
| `coeffMap` | `RationalFn.mapCoeffs` with all six hypotheses discharged from a `RingHom`; zero reflection is Mathlib's `map_eq_zero f`. |
| `toRatFunc_coeffMap` | `coeffMap` denotes `RatFunc.mapRingHom`; SPEC-named. |
| `mapHom` | `coeffMap` bundled as a ring homomorphism. |
| `toRatFunc_mapHom`, `coeffMap_eq_mapHom` | Bundled and unbundled forms agree; both SPEC-named. |
| `mapHom_injective` | Injectivity along a field embedding; by `coeffMap_eq_mapHom` it is also injectivity of `coeffMap`. |
| `mapHom_id`, `mapHom_comp` | Functoriality, proved coefficientwise on the executable map. |
| `mapHom_C`, `mapHom_X` | Simp characterizations on the generators; addition and multiplication are the `RingHom` laws of `mapHom`. |

## Eval

| Declaration | API and proof assessment |
| --- | --- |
| `eval_toRatFunc` | Mathlib's total evaluation computes the stored quotient. |
| `eval?_eq_some` | Partial evaluation agrees with Mathlib exactly at nonvanishing canonical denominators; SPEC-named. |
| `eval?_eq_none` | Poles are exactly zeros of the canonical denominator. |
| `eval_eq_zero_of_none` | At poles Mathlib's total evaluation returns zero, documenting the divergence from `eval?`. |
| `eval?_normalize` | Evaluating a normalization agrees with the raw input fraction wherever its denominator is nonzero. |

## Removed

These seven declarations were deleted; each former call site now uses the
replacement shown. Removing `coeffMap_injective`, `coeffMap_C` and
`coeffMap_X` left `mapHom_injective` and `coeffMap_eq_mapHom` without named
users; both are retained as SPEC-required.

| Declaration | Replacement at former call sites |
| --- | --- |
| `monic_den` | No call site. It follows from `den_toRatFunc` and Mathlib's `RatFunc.monic_denom`. |
| `coeff_zero_iff` | `fun _ => _root_.map_eq_zero f` in `toPolynomial_map` and `coeffMap`, and at three uses in `HexOrderedFnTheory/Infinitesimal.lean` (`lowestIndex_map`, `lowestCoeff_map`). |
| `coeffMap_injective` | No call site. `mapHom_injective` with `coeffMap_eq_mapHom`. |
| `coeffMap_add`, `coeffMap_mul` | No call site. `coeffMap_eq_mapHom` with `map_add`/`map_mul`. |
| `coeffMap_C`, `coeffMap_X` | No call site. `coeffMap_eq_mapHom` with `mapHom_C`/`mapHom_X`. |
