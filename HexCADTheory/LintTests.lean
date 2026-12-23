/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCAD
import HexCADTheory
import Batteries.Linter
import Mathlib.Tactic.Linter.Lint

/-!
# Lint regression for the CAD theory library

This file intentionally uses legacy file syntax rather than `module`. Imported
docstring metadata is not available to the linter through module imports,
which would make every imported declaration appear undocumented.

The runs cover the Mathlib-free library `HexCAD` and its Mathlib companion
`HexCADTheory`. Batteries' default linter set includes `docBlame`; adding
`docBlameThm` makes theorem docstring coverage build-enforced too.
-/

#lint- docBlameThm in HexCADTheory

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding the compiler-generated enum constructor-index theorems
(`ofNat_ctorIdx`, for `Mode` and `Operator`), which have no source position for a docstring. All
other declarations are passed to Batteries' `docBlameThm`. -/
@[env_linter disabled] def cadDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then return none
      docBlameThm.test declName }

#lint- cadDocBlameThm in HexCAD
