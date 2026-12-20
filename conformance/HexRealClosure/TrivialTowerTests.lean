/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.TrivialChecks

/-!
# Executable runner for the trivial-tower checks

`main` runs `Trivial.Checks.check` from `TrivialChecks` through `runWith` as a compiled executable
(`hexrealclosure_trivial_tests`), so the trivial-path comparisons run natively rather than
under the interpreter.

- **Oracle:** none (the checks compare the trivial path against the independent real-algebraic
  path, see `TrivialChecks`)
- **Mode:** always
- **Covered operations:**
  - `Trivial.Checks.check`
- **Covered properties:**
  - native roots of each fixture, converted through `Map.output`, equal the backend roots with
    multiplicities
  - `compareRoots` agrees with native root comparison, including equality of `∛2` selected from
    the non-monic reducible `3(X³ - 2)(X - 3)` and from `X³ - 2`
  - conversion preserves `a³ = 2`, inverses, totalized `0⁻¹ = 0`, comparison, and the nested root
    `b² = a` selected by a Thom encoding
  - a value written in the nested context reads back, and a predecessor value is rejected
- **Covered edge cases:**
  - the zero polynomial and a constant
  - repeated roots with algebraic coefficients
  - a cubic with non-real conjugates
  - a root at zero
-/

public def main : IO Unit :=
  Hex.RealClosure.Trivial.Checks.runWith Hex.RealClosure.Trivial.Checks.check
