/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealFormula
import Batteries.Linter
import Mathlib.Tactic.Linter.Lint

/-!
# Lint regression for the real formula library

This file intentionally uses legacy file syntax rather than `module`. Imported
docstring metadata is not available to the linter through module imports,
which would make every imported declaration appear undocumented.

The run covers the Mathlib-free library `HexRealFormula`. Batteries' default
linter set includes `docBlame`; the theorem linter below makes theorem
docstring coverage build-enforced too.
-/

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding compiler-generated enum constructor-index
theorems and instances, which `docBlame` also skips: the `ReflBEq` and
`LawfulBEq` instances derived for `Cmp`, `Quantifier` and `Kernel.Body` are
theorems with no source position for a docstring. -/
@[env_linter disabled] def realFormulaDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then return none
      if ← Lean.Meta.isInstance declName then return none
      docBlameThm.test declName }

#lint- realFormulaDocBlameThm in HexRealFormula
