/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexReflect
import HexReflectTheory
import Batteries.Linter
import Mathlib.Tactic.Linter.Lint

/-!
# Lint regression for `HexReflect`

This file intentionally uses legacy file syntax rather than `module`. Imported
docstring metadata is not available to the linter through module imports,
which would make every imported declaration appear undocumented.

The run covers the Mathlib-free library `HexReflect`, which cannot carry
`@[nolint]` attributes because it does not depend on Batteries. The run uses
every default linter, with two changes: theorem docstrings are checked too, and
`unusedArguments` skips `Hex.Reflect.Budget.set`, whose one-field body does not
read the budget it updates.

A second run covers the theory companion `HexReflectTheory` with every enabled
environment linter, Batteries' and Mathlib's, and theorem docstrings.
-/

namespace Hex.Reflect.Lint

open Batteries Batteries.Linter

/-- `docBlameThm`, excluding compiler-generated enum constructor-index
theorems that cannot carry a source docstring. -/
@[env_linter disabled] def reflectDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then return none
      docBlameThm.test declName }

/-- `unusedArguments`, excluding `Hex.Reflect.Budget.set`. -/
@[env_linter disabled] def reflectUnusedArguments : Linter :=
  { unusedArguments with
    test := fun declName => do
      if declName == ``Hex.Reflect.Budget.set then return none
      unusedArguments.test declName }

end Hex.Reflect.Lint

#lint- only deprecatedNoSince docBlame impossibleInstance nonClassInstance simpComm simpNF
  structureInType synTaut unusedHavesSuffices reflectUnusedArguments reflectDocBlameThm
  in HexReflect

#lint- reflectDocBlameThm in HexReflectTheory
