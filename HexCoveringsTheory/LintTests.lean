/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCoverings
import HexCoveringsTheory
import Batteries.Linter
import Mathlib.Tactic.Linter.Lint

/-!
# Lint regression for the covering libraries

This file intentionally uses legacy file syntax rather than `module`. Imported
docstring metadata is not available to the linter through module imports,
which would make every imported declaration appear undocumented.

The runs cover the Mathlib-free library `HexCoverings` and its Mathlib companion
`HexCoveringsTheory`. Batteries' default linter set includes `docBlame`; the
theorem linter below makes theorem docstring coverage build-enforced too.

`HexCoverings` cannot carry `@[nolint]` attributes because it does not depend on
Batteries, so its run replaces `unusedArguments` with a copy that skips the
declaration whose unused argument is kept on purpose.
-/

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding compiler-generated enum constructor-index theorems, which have no
source position for a docstring. All other declarations are passed to Batteries' `docBlameThm`,
which checks theorems and Prop-valued projections subject to its private and automatic
declaration exclusions. -/
@[env_linter disabled] def coveringsTheoryDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then return none
      docBlameThm.test declName }

open Batteries Batteries.Linter in
/-- `unusedArguments`, excluding `Hex.Coverings.prefixSignM`, whose `MonadCharge` argument keeps
the uniform signature of the ticked lifting functions; its body and callees charge nothing. -/
@[env_linter disabled] def coveringsUnusedArguments : Linter :=
  { unusedArguments with
    test := fun declName => do
      if declName == ``Hex.Coverings.prefixSignM then return none
      unusedArguments.test declName }

open Batteries Batteries.Linter in
/-- `defsWithUnderscore`, excluding the two anonymous instances to which Lean gives
package-suffixed names, `Hex.Coverings.instHashableMono_hexCoverings` and
`Hex.Coverings.Cert.instInhabitedDensePolyRat_hexCoverings`. -/
@[env_linter disabled] def coveringsDefsWithUnderscore : Linter :=
  { Mathlib.Linter.Style.nameCheck.defsWithUnderscore with
    test := fun declName => do
      if declName == `Hex.Coverings.instHashableMono_hexCoverings ||
          declName == `Hex.Coverings.Cert.instInhabitedDensePolyRat_hexCoverings then
        return none
      Mathlib.Linter.Style.nameCheck.defsWithUnderscore.test declName }

#lint- only deprecatedNoSince docBlame impossibleInstance nonClassInstance simpComm simpNF
  structureInType synTaut unusedHavesSuffices coveringsDefsWithUnderscore tacticDocs tacticAlt
  subsetDotNotationLinter coveringsUnusedArguments coveringsTheoryDocBlameThm in HexCoverings
#lint- coveringsTheoryDocBlameThm in HexCoveringsTheory
