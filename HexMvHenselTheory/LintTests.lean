/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Batteries.Linter
public import Mathlib.Tactic.Linter.Lint
import all HexMvHensel
import all HexMvHensel.Box
import all HexMvHensel.Cert
import all HexMvHensel.Complete
import all HexMvHensel.Diophantine
import all HexMvHensel.Fiber
import all HexMvHensel.Frame
import all HexMvHensel.Hom
import all HexMvHensel.Lift
import all HexMvHensel.Modulus
import all HexMvHensel.Prefix
import all HexMvHensel.Products
import all HexMvHensel.Reduced
import all HexMvHensel.Seed
import all HexMvHensel.Shift
import all HexMvHensel.Uni
import all HexMvHensel.Unique
import all HexMvHenselTheory
import all HexMvHenselTheory.Bound
import all HexMvHenselTheory.Coordinates
import all HexMvHenselTheory.Correspondence
import all HexMvHenselTheory.Ideal
import all HexMvHenselTheory.Irred

/-!
# Lint regression for the multivariate Hensel lifting libraries

Docstrings of imported declarations are private module data, so this file
imports every linted module with `import all`; with a plain import every
imported declaration would appear undocumented.

The runs cover the Mathlib-free library `HexMvHensel` and its Mathlib
companion `HexMvHenselTheory`. Batteries' default linter set includes
`docBlame`; the theorem linter below makes theorem docstring coverage
build-enforced too.

`HexMvHensel` cannot carry `@[nolint]` attributes because it does not depend on
Batteries, so its run replaces `unusedArguments` with a copy that skips the
declarations whose unused arguments are kept on purpose.
-/

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding compiler-generated enum constructor-index
theorems and equation lemmas, which cannot carry a source docstring. Core does
not reserve the names of equation lemmas generated in a module imported with
`import all`, so `docBlameThm` alone would report them here. -/
@[env_linter disabled] public meta def mvHenselDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then return none
      if let some (fn, _) := Lean.Meta.declFromEqLikeName (← Lean.getEnv) declName then
        if ((← Lean.getConstInfo declName).type.find? (·.isConstOf fn)).isSome then return none
      docBlameThm.test declName }

open Batteries Batteries.Linter in
/-- `unusedArguments`, excluding `imageAtFast`, which keeps the signature of
`imageAt` for `@[csimp]`. -/
@[env_linter disabled] public meta def mvHenselUnusedArguments : Linter :=
  { unusedArguments with
    test := fun declName => do
      if declName == ``Hex.MvHensel.imageAtFast then
        return none
      unusedArguments.test declName }

#lint- only deprecatedNoSince docBlame impossibleInstance nonClassInstance simpComm simpNF
  structureInType synTaut unusedHavesSuffices defsWithUnderscore tacticDocs tacticAlt
  subsetDotNotationLinter mvHenselUnusedArguments mvHenselDocBlameThm in HexMvHensel
#lint- mvHenselDocBlameThm in HexMvHenselTheory
