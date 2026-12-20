/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Batteries.Linter
public import Mathlib.Tactic.Linter.Lint
import all HexMvFactor
import all HexMvFactor.Decomp
import all HexMvFactor.Eez
import all HexMvFactor.Factor
import all HexMvFactor.Input
import all HexMvFactor.Irred
import all HexMvFactor.IrredData
import all HexMvFactor.KronLaws
import all HexMvFactor.Kronecker
import all HexMvFactor.Leading
import all HexMvFactor.Point

/-!
# Lint regression for the multivariate factorization library

Docstrings of imported declarations are private module data, so this file
imports every linted module with `import all`; with a plain import every
imported declaration would appear undocumented.

The run covers the Mathlib-free library `HexMvFactor`. Batteries' default linter set
includes `docBlame`; the theorem linter below makes theorem docstring
coverage build-enforced too.
-/

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding compiler-generated enum constructor-index
theorems and equation lemmas, which cannot carry a source docstring. Core does
not reserve the names of equation lemmas generated in a module imported with
`import all`, so `docBlameThm` alone would report them here. -/
@[env_linter disabled] public meta def mvFactorDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if declName.components.getLast? == some `ofNat_ctorIdx then return none
      if let some (fn, _) := Lean.Meta.declFromEqLikeName (← Lean.getEnv) declName then
        if ((← Lean.getConstInfo declName).type.find? (·.isConstOf fn)).isSome then return none
      docBlameThm.test declName }

#lint- mvFactorDocBlameThm in HexMvFactor
