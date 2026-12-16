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
  - those listed in `TrivialChecks`
- **Covered edge cases:**
  - those listed in `TrivialChecks`
-/

public def main : IO Unit :=
  Hex.RealClosure.Trivial.Checks.runWith Hex.RealClosure.Trivial.Checks.check
