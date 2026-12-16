# RationalFn Theory declaration acceptance

This records the Phase-6 "no dead or unreferenced declarations" assessment of
`HexRationalFnTheory` at the source commit in [manifest.json](manifest.json).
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
| `Correspondence` | 65 | 24 | [Assessment](companion.md#correspondence) |
| `Eval` | 5 | 3 | [Assessment](companion.md#eval) |

All 27 zero-reference declarations are retained with the dispositions in
[zero-references.md](zero-references.md): SPEC-named or SPEC-required theorems
(`algEquiv`, `normalize_spec`, `split_spec`, `eval?_eq_some`, the derivative,
injectivity, identity and composition laws), existing anonymous compiled
examples (`coreField_eq`, `toRatFunc_pow`, `eval_eq_zero_of_none`), and
public simp or characterizing API on the executed operations.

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

## Generality and naming observations

- `coeff_zero_iff` (`f a = 0 ↔ a = 0` for a ring homomorphism of fields) is
  Mathlib's `map_eq_zero f`. It is used by name in `HexOrderedFnTheory`, so
  replacing it is an API change across two libraries rather than a dead
  declaration.
- `map_nonzero` is the non-zero-divisor side condition of
  `RatFunc.mapRingHom` and is also consumed by `HexRealClosureTheory`.
- The umbrella `HexRationalFnTheory.lean` publicly imports
  `HexRationalFnTheory.Tests`, so an ordinary `import HexRationalFnTheory`
  also loads the test examples and the `Tests.pole`/`Tests.cert` definitions.

## Axioms

Every one of the 138 compiled constants attributed to the two companion
modules, including generated declarations, depends on a subset of `propext`,
`Classical.choice`, `Quot.sound`. No constant depends on `sorryAx` or any
other axiom.
