/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexVirtualSubstTheory
import Batteries.Linter
import Mathlib.Tactic.Linter.Lint

/-!
# Lint regression for the virtual substitution theory library

This file intentionally uses legacy file syntax rather than `module`. Imported
docstring metadata is not available to the linter through module imports,
which would make every imported declaration appear undocumented.

The run covers the Mathlib companion `HexVirtualSubstTheory`. Batteries' default
linter set includes `docBlame`; the theorem linter below makes theorem docstring
coverage build-enforced too.
-/

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding compiler-generated enum constructor-index theorems, which have no
source position for a docstring. All other declarations are passed to Batteries' `docBlameThm`,
which checks theorems and Prop-valued projections subject to its private and automatic
declaration exclusions. -/
@[env_linter disabled] def virtualSubstTheoryDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then return none
      docBlameThm.test declName }

#lint- virtualSubstTheoryDocBlameThm in HexVirtualSubstTheory
