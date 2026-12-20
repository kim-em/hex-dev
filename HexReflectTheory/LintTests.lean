/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Batteries.Linter
public import Mathlib.Tactic.Linter.Lint
import all HexReflect
import all HexReflect.Budget
import all HexReflect.Convert
import all HexReflect.Kernel
import all HexReflect.KernelResidue
import all HexReflect.Proof
import all HexReflect.Provider
import all HexReflect.Result
import all HexReflect.Session
import all HexReflect.State

/-!
# Lint regression for `HexReflect`

Docstrings of imported declarations are private module data, so this file
imports every linted module with `import all`; with a plain import every
imported declaration would appear undocumented.

The run covers the Mathlib-free library `HexReflect`, which cannot carry
`@[nolint]` attributes because it does not depend on Batteries. The run uses
every default linter, with two changes: theorem docstrings are checked too, and
`unusedArguments` skips `Hex.Reflect.Budget.set`, whose one-field body does not
read the budget it updates.
-/

namespace Hex.Reflect.Lint

open Batteries Batteries.Linter

/-- `docBlameThm`, excluding compiler-generated enum constructor-index
theorems and equation lemmas, which cannot carry a source docstring. Core does
not reserve the names of equation lemmas generated in a module imported with
`import all`, so `docBlameThm` alone would report them here. -/
@[env_linter disabled] public meta def reflectDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then return none
      if let some (fn, _) := Lean.Meta.declFromEqLikeName (← Lean.getEnv) declName then
        if ((← Lean.getConstInfo declName).type.find? (·.isConstOf fn)).isSome then return none
      docBlameThm.test declName }

/-- `unusedArguments`, excluding `Hex.Reflect.Budget.set`. -/
@[env_linter disabled] public meta def reflectUnusedArguments : Linter :=
  { unusedArguments with
    test := fun declName => do
      if declName == ``Hex.Reflect.Budget.set then return none
      unusedArguments.test declName }

end Hex.Reflect.Lint

#lint- only deprecatedNoSince docBlame impossibleInstance nonClassInstance simpComm simpNF
  structureInType synTaut unusedHavesSuffices reflectUnusedArguments reflectDocBlameThm
  in HexReflect
