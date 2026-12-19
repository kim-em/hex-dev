/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexMvGcdTheory
import Batteries.Linter
import Mathlib.Tactic.Linter.Lint

/-!
# Lint regression for the multivariate gcd library

This file intentionally uses legacy file syntax rather than `module`. Imported
docstring metadata is not available to the linter through module imports,
which would make every imported declaration appear undocumented.

The runs cover the Mathlib-free library `HexMvGcd` and its Mathlib companion
`HexMvGcdTheory`. Batteries' default linter set includes `docBlame`; the
theorem linter below makes theorem docstring coverage build-enforced too.

`HexMvGcd` cannot carry `@[nolint]` attributes because it does not depend on
Batteries, so its run replaces `unusedArguments` with a copy that skips the
declarations whose unused arguments are kept on purpose.
-/

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding compiler-generated enum constructor-index
theorems that cannot carry a source docstring. -/
@[env_linter disabled] def mvGcdDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then return none
      docBlameThm.test declName }

open Batteries Batteries.Linter in
/-- `unusedArguments`, excluding `imageTerms`, which keeps the signature of
`imageAt` for `@[csimp]`, and `lcm_normalized` and `radical`, which keep their
unused instance arguments in their signatures. -/
@[env_linter disabled] def mvGcdUnusedArguments : Linter :=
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
