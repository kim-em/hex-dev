/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealFormula
import HexRealFormulaTheory
import Batteries.Linter
import Mathlib.Tactic.Linter.Lint

/-!
# Lint regression for the real formula library

This file intentionally uses legacy file syntax rather than `module`. Imported
docstring metadata is not available to the linter through module imports,
which would make every imported declaration appear undocumented.

The runs cover the Mathlib-free library `HexRealFormula` and its Mathlib
companion `HexRealFormulaTheory`. Batteries' default linter set includes
`docBlame`; the theorem linter below makes theorem docstring coverage
build-enforced too.
-/

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding compiler-generated enum constructor-index
theorems and the `ReflBEq` and `LawfulBEq` instances derived for `Cmp`,
`Quantifier` and `Kernel.Body`: these are theorems that `deriving` generates,
with no source position for a docstring. All other declarations are passed to Batteries'
`docBlameThm`, which checks theorems and Prop-valued projections subject to its private and
automatic declaration exclusions. An instance implemented as a theorem can be checked. -/
@[env_linter disabled] def realFormulaDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then return none
      if [``Hex.RealFormula.instReflBEqCmp, ``Hex.RealFormula.instLawfulBEqCmp,
          ``Hex.RealFormula.instReflBEqQuantifier, ``Hex.RealFormula.instLawfulBEqQuantifier,
          ``Hex.RealFormula.Kernel.instReflBEqBody,
          ``Hex.RealFormula.Kernel.instLawfulBEqBody].contains declName then
        return none
      docBlameThm.test declName }

#lint- realFormulaDocBlameThm in HexRealFormula
#lint- realFormulaDocBlameThm in HexRealFormulaTheory
