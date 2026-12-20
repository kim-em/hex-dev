/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Batteries.Linter
public import Mathlib.Tactic.Linter.Lint
import all HexMvGcd
import all HexMvGcd.Brown
import all HexMvGcd.Cert
import all HexMvGcd.CertData
import all HexMvGcd.Coeff
import all HexMvGcd.Content
import all HexMvGcd.Divide
import all HexMvGcd.Fast
import all HexMvGcd.Gauss
import all HexMvGcd.Gcd
import all HexMvGcd.Heu
import all HexMvGcd.Instances
import all HexMvGcd.Normalize
import all HexMvGcd.Prs
import all HexMvGcd.Squarefree
import all HexMvGcd.Squarefree.Basic
import all HexMvGcd.Squarefree.Core
import all HexMvGcd.Squarefree.Int
import all HexMvGcd.View
import all HexMvGcd.ZPoly
import all HexMvGcd.Zippel
import all HexMvGcdTheory
import all HexMvGcdTheory.Decide
import all HexMvGcdTheory.Gcd
import all HexMvGcdTheory.Squarefree

/-!
# Lint regression for the multivariate gcd library

Docstrings of imported declarations are private module data, so this file
imports every linted module with `import all`; with a plain import every
imported declaration would appear undocumented.

The runs cover the Mathlib-free library `HexMvGcd` and its Mathlib companion
`HexMvGcdTheory`. Batteries' default linter set includes `docBlame`; the
theorem linter below makes theorem docstring coverage build-enforced too.

`HexMvGcd` cannot carry `@[nolint]` attributes because it does not depend on
Batteries, so its run replaces `unusedArguments` with a copy that skips the
declarations whose unused arguments are kept on purpose.
-/

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding compiler-generated enum constructor-index
theorems and equation lemmas, which cannot carry a source docstring. Core does
not reserve the names of equation lemmas generated in a module imported with
`import all`, so `docBlameThm` alone would report them here. -/
@[env_linter disabled] public meta def mvGcdDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then return none
      if let some (fn, _) := Lean.Meta.declFromEqLikeName (← Lean.getEnv) declName then
        if ((← Lean.getConstInfo declName).type.find? (·.isConstOf fn)).isSome then return none
      docBlameThm.test declName }

open Batteries Batteries.Linter in
/-- `unusedArguments`, excluding `imageTerms`, which keeps the signature of
`imageAt` for `@[csimp]`, and `lcm_normalized` and `radical`, which keep their
unused instance arguments in their signatures. -/
@[env_linter disabled] public meta def mvGcdUnusedArguments : Linter :=
  { unusedArguments with
    test := fun declName => do
      if declName == ``Hex.MvPoly.imageTerms ||
          declName == ``Hex.MvPoly.lcm_normalized ||
          declName == ``Hex.MvPoly.radical then
        return none
      unusedArguments.test declName }

#lint- only deprecatedNoSince docBlame impossibleInstance nonClassInstance simpComm simpNF
  structureInType synTaut unusedHavesSuffices defsWithUnderscore tacticDocs tacticAlt
  subsetDotNotationLinter mvGcdUnusedArguments mvGcdDocBlameThm in HexMvGcd
#lint- mvGcdDocBlameThm in HexMvGcdTheory
