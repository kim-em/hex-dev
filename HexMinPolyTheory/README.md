# hex-min-poly-theory

Part of [`hex`](https://github.com/kim-em/hex-dev), a computer algebra
library for Lean 4. The aim is fast executable code, fully verified, built
with spec-driven development.

`hex-min-poly-theory` is the theory companion of
[`hex-min-poly`](https://github.com/kim-em/hex-dev/tree/main/HexMinPoly). It depends on
that computational library, `hex-matrix-theory`, `hex-poly-theory`,
`hex-char-poly-theory`, and Mathlib.

# Quickstart

`hex-min-poly-theory` is not released as a separate repository yet. It builds in
the [`hex-dev`](https://github.com/kim-em/hex-dev) monorepo with
`lake build HexMinPolyTheory`.

```lean
import HexMinPolyTheory

open HexMinPolyTheory

#check equiv_minPoly
#check vecMinPoly_dvd_iff
#check minPoly_dvd_charPoly
#check minPoly_transpose
#check minPoly_conj
```

# Functionality

- `equiv_minPoly` identifies the executable result with Mathlib's `minpoly`;
- `vectorEquiv_evalVec` transports matrix-polynomial vector evaluation to
  Mathlib's `aeval`;
- `vecMinPoly_dvd_iff` characterizes vector annihilators after conversion;
- `equiv_lcm` identifies executable monic LCM with normalized Mathlib LCM;
- `minPoly_dvd_charPoly` and `degree?_minPoly_le` derive the standard
  characteristic-polynomial bounds;
- `minPoly_transpose` and `minPoly_conj` establish transpose and similarity
  invariance.

# Verification

The bridge is fully proved for matrices over fields with decidable equality.
The central theorem is:

```lean
theorem equiv_minPoly (A : Hex.Matrix F n n) :
    equiv (Hex.Matrix.minPoly A) = minpoly F (matrixEquiv A)
```

The proof uses the executable monicity, annihilation, and divisibility
contracts to invoke Mathlib's uniqueness theorem. The executable algorithm
and its division-free certificate checker remain in
[`hex-min-poly`](https://github.com/kim-em/hex-dev/tree/main/HexMinPoly).

# Contributing

Development happens in the [`hex-dev`](https://github.com/kim-em/hex-dev)
monorepo. Contributions are welcome as pull requests to the `SPEC/` directory:
describe the behaviour you want and leave the implementation to the
maintainer.
