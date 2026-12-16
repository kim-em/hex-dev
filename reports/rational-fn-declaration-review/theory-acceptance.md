# RationalFn Theory declaration acceptance

This records the Phase-6 "no dead or unreferenced declarations" assessment of
`HexRationalFnTheory` with the module hashes in [manifest.json](manifest.json).
It covers the two production modules; `HexRationalFnTheory/Tests.lean` is a
test module. The assessment changes no executable operation, theorem
statement or package requirement.

## Scope and individual review

The [individual assessment](companion.md) treats every handwritten
declaration, including the two named instances (`field`, `algebra`) and the
private helper `toPolynomial_map`. Reference counts come from the compiled
[inventory](declaration-use.json); they do not replace the individual review.

| Module | Handwritten declarations | Zero named users | Individual assessment |
| --- | ---: | ---: | --- |
| `Correspondence` | 58 | 20 | [Assessment](companion.md#correspondence) |
| `Eval` | 5 | 3 | [Assessment](companion.md#eval) |

All 23 zero-reference declarations are retained with the dispositions in
[zero-references.md](zero-references.md): SPEC-named or SPEC-required theorems
(`algEquiv`, `normalize_spec`, `split_spec`, `eval?_eq_some`, the derivative,
injectivity, identity and composition laws, `coeffMap_eq_mapHom`), existing
anonymous compiled examples (`coreField_eq`, `toRatFunc_pow`,
`eval_eq_zero_of_none`), and public simp or characterizing API on the
executed operations. Seven declarations were removed (`monic_den`,
`coeff_zero_iff`, `coeffMap_injective`, `coeffMap_add`, `coeffMap_mul`,
`coeffMap_C`, `coeffMap_X`), which left `mapHom_injective` and
`coeffMap_eq_mapHom` without named users; see [Removed](companion.md#removed).

## Acceptance points

- **The correspondence characterizes the executed operations.**
  `toRatFunc_add` and `toRatFunc_mul` are proved from the computational
  `add_spec`/`mul_spec`, which describe the cancelling algorithms that
  actually run. `num_toRatFunc` and `den_toRatFunc` identify the stored
  components with Mathlib's canonical `num`/`denom`, the strongest form of the
  invariant. `normalize_spec`/`normalizeWith_spec` and `check_sound` restate
  this for normalization under any lawful plan and for certificate replay.
- **Instances preserve the executable data.** `field` is built with
  `Field.ofMinimalAxioms` from the computational laws, and every data field
  (`sub`, `div`, `nsmul`, `zsmul`, `npow`, `zpow`, casts) is set to the
  executable definition. Tests check the `nsmul` and `zsmul` paths by `rfl`.
  `coreField_eq` (rfl) and `ratField_eq` show the Mathlib-induced
  `Lean.Grind.Field` agrees with the core one on `RationalFn K` and `ℚ`, so
  towers built through either path coincide; `HexOrderedFnTheory` and
  `HexRealClosureTheory` consume both.
- **Coefficient maps run the executable map.** `coeffMap` is
  `RationalFn.mapCoeffs` with hypotheses discharged from a `RingHom`;
  `mapHom` bundles the same function (`coeffMap_eq_mapHom` is `rfl`).
  Identity and composition are proved coefficientwise on that function.
- **Partial evaluation is not conflated with total evaluation.**
  `eval?_eq_some`/`eval?_eq_none` characterize `RationalFn.eval?` by
  nonvanishing of the canonical denominator, and `eval_eq_zero_of_none`
  records that Mathlib's `RatFunc.eval` returns zero at poles.
- **Private helper used.** `toPolynomial_map` is used by
  `toRatFunc_coeffMap`.

## Placement

- Zero reflection for coefficient maps uses Mathlib's `map_eq_zero f`
  directly, including in `HexOrderedFnTheory`.
- `map_nonzero` is the non-zero-divisor side condition of
  `RatFunc.mapRingHom` and is also consumed by `HexRealClosureTheory`.
- The umbrella `HexRationalFnTheory.lean` exports only `Correspondence` and
  `Eval`. `HexRationalFnTheory.Tests` and `LintTests` form the
  `HexRationalFnTests` library.
- Injectivity, constants, the indeterminate, addition and multiplication of
  coefficient transport are stated once, on `mapHom`; `coeffMap_eq_mapHom`
  (rfl) transfers them to the executable `coeffMap`.

## Axioms

Every one of the 132 compiled constants attributed to the two companion
modules, including generated declarations, depends on a subset of `propext`,
`Classical.choice`, `Quot.sound`. No constant depends on `sorryAx` or any
other axiom.
