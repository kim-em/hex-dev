/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealCoefficients
import Batteries.Linter
import Mathlib.Tactic.Linter.Lint

/-!
# Lint regression for the coefficient handlers of `rcf`

This file intentionally uses legacy file syntax rather than `module`. Imported
docstring metadata is not available to the linter through module imports, which
would make every imported declaration appear undocumented.

Beyond Batteries' default linter set (which already includes `docBlame` for
defs, structures, and other non-theorem declarations), this run enables
theorem docstring coverage via `docBlameThm'` below, so the docstring coverage
of public declarations required by `SPEC/design-principles.md` is
build-enforced. `docBlame` is listed explicitly to record that the bar depends
on it. Both linters skip private declarations: the docstrings that the bar
requires on non-obvious private helpers are not checked here.
-/

/-- `docBlameThm`, minus the compiler-generated `I.ofNat_ctorIdx` theorem of each
enum inductive `I`: a declaration is skipped only when its last component is
`ofNat_ctorIdx` and its prefix is an inductive type. Batteries'
`Environment.isAutoDecl` filter recognises `ofNat`, `toCtorIdx` and `ctorIdx`,
but not `ofNat_ctorIdx`, so plain `docBlameThm` reports those theorems as
undocumented; `@[nolint]` cannot repair this from here because it only applies
in the defining module. -/
@[env_linter disabled] def docBlameThm' : Batteries.Linter :=
  { Batteries.Linter.docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then
        if let some (.inductInfo _) := (← Lean.getEnv).find? declName.getPrefix then
          return none
      Batteries.Linter.docBlameThm.test declName }

#lint- docBlame docBlameThm' in HexRealCoefficients
