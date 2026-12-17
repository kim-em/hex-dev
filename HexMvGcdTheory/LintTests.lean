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
-/

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding compiler-generated enum constructor-index
theorems that cannot carry a source docstring. -/
@[env_linter disabled] def mvGcdDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then return none
      docBlameThm.test declName }

#lint- mvGcdDocBlameThm in HexMvGcd
#lint- mvGcdDocBlameThm in HexMvGcdTheory
