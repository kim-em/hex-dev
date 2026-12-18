# hex-real-algebraic-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-real-algebraic-theory` is the theory companion of
[`hex-real-algebraic`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraic). It
interprets each `RealAlgebraicNumber` as a real number, proves that the
executable operations agree with those on `ℝ` and `ℂ`, and makes
`RealAlgebraicNumber` a real closed ordered field whose field and order
operations are the executable ones. It depends on
[`hex-real-algebraic`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraic),
[`hex-number-field-theory`](https://github.com/leanprover/hex-number-field-theory),
[`hex-real-roots-theory`](https://github.com/leanprover/hex-real-roots-theory)
and Mathlib.

# Quickstart

`hex-real-algebraic-theory` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexRealAlgebraicTheory`.

```lean
import HexRealAlgebraicTheory

open Hex

-- The executable values form a real closed ordered field.
example : IsRealClosed RealAlgebraicNumber := inferInstance

-- `toReal` is injective, and its image is exactly the real algebraic numbers.
#check @RealAlgebraicNumber.toReal_injective
example (r : ℝ) : r ∈ Set.range RealAlgebraicNumber.toReal ↔ IsAlgebraic ℚ r :=
  RealAlgebraicNumber.range_toReal r

-- Executable comparison and rounding agree with `ℝ`.
example (a b : RealAlgebraicNumber) : compare a b = compare a.toReal b.toReal :=
  RealAlgebraicNumber.compare_eq a b
example (a : RealAlgebraicNumber) : a.floor = ⌊a.toReal⌋ :=
  RealAlgebraicNumber.floor_toReal a

-- The root driver is complete, sorted, and reports exact multiplicities.
#check @RealAlgebraicPoly.roots_spec
```

# Functionality

- `Field`, `LinearOrder`, `IsStrictOrderedRing`, `FloorRing` and
  `IsRealClosed` instances on `RealAlgebraicNumber`; the field and order
  instances use the executable operations, so they still compute.
- `instLaws` proves the `RealAlgebraicNumber.Laws` class that the
  Mathlib-free library's core order and `grind` instances assume.
- `RealAlgebraicNumber.toReal`, with `toReal_injective`, the ring
  homomorphism `toRealHom`, the order embedding `toRealOrderEmbedding`,
  `isAlgebraic` and `range_toReal`.
- Agreement with `ℝ` for arithmetic, casts, `compare_eq`, `min`, `max`,
  `sign_eq`, `abs_eq`, `floor_toReal`, `ceil_toReal`, `toRat?_eq_some`,
  `approx_error`, square roots (`sqrt_square`, `sqrt?_eq_none`) and
  `repr_roundtrip`.
- `RealAlgebraicPoly.toPolynomial` and `ofPolynomial` between the executable
  polynomials and `ℝ[X]`; `roots_spec` for the root driver and
  `mem_realAlgebraicRoots_iff` and `realAlgebraicRoots_nodup` for integer
  polynomials.
- For complex algebraic numbers: `re_toReal`, `im_toReal`, `re_add_im`,
  `le_parts`, `normSq_toReal`, `abs_toReal`, `abs_mul` and `abs_sq`.
- `signField_eq`: `signField` returns the sign of the real embedding.

# Verification

Every operation of
[`hex-real-algebraic`](https://github.com/kim-em/hex-dev/tree/main/HexRealAlgebraic) has a
proved correspondence with Mathlib, and the library contains no `sorry`.
The headline results are real-closedness, the description of the image of
`toReal`, and the specification of the root driver:

```lean
instance instIsRealClosed : IsRealClosed RealAlgebraicNumber

theorem range_toReal (r : ℝ) : r ∈ Set.range toReal ↔ IsAlgebraic ℚ r

theorem roots_spec (f : RealAlgebraicPoly) :
    (f.roots = .all ↔ f.toPolynomial = 0) ∧
    (∀ x : ℝ, f.roots.Contains x ↔ f.toPolynomial.eval x = 0) ∧
    (∀ a : RealAlgebraicNumber, f.roots.contains a = true ↔
      f.toPolynomial.eval a.toReal = 0) ∧
    f.roots.toArray.toList.Pairwise (fun a b => a.root < b.root) ∧
    (∀ s ∈ f.roots.toArray,
      s.multiplicity = f.toPolynomial.rootMultiplicity s.root.toReal ∧
        0 < s.multiplicity)
```

The correspondence theorems for the faster comparison strategies and array
sorting described in the SPEC are not provided, because those strategies are
not yet implemented.

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
