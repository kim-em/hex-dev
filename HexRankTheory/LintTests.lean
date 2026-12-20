/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Batteries.Linter
public import Mathlib.Tactic.Linter.Lint
import all HexRank
import all HexRank.Cert
import all HexRank.Check
import all HexRank.Int
import all HexRank.Kernel
import all HexRank.PolyProduce
import all HexRank.Polynomial
import all HexRank.Produce
import all HexRank.Reduce
import all HexRank.ReduceImpl
import all HexRankTheory
import all HexRankTheory.Bordered
import all HexRankTheory.Cert
import all HexRankTheory.Decomposition
import all HexRankTheory.Echelon
import all HexRankTheory.Extension
import all HexRankTheory.Invariant
import all HexRankTheory.Kernel
import all HexRankTheory.Modular
import all HexRankTheory.NumberField
import all HexRankTheory.NumberFieldTactic
import all HexRankTheory.PolyExpr
import all HexRankTheory.Polynomial
import all HexRankTheory.Produce
import all HexRankTheory.Profile
import all HexRankTheory.Quadratic
import all HexRankTheory.QuadraticTactic
import all HexRankTheory.Quotient
import all HexRankTheory.Rational
import all HexRankTheory.RowProfile
import all HexRankTheory.Sound
import all HexRankTheory.Tactic

/-!
# Lint regression for the rank libraries

Docstrings of imported declarations are private module data, so this file
imports every linted module with `import all`; with a plain import every
imported declaration would appear undocumented.

The runs cover the Mathlib-free library `HexRank` and its companion
`HexRankTheory`, including the optional number-field tactic handler. Batteries'
default linter set includes `docBlame`; `docBlameThm` makes theorem docstring
coverage build-enforced too.
-/

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding equation lemmas, which cannot carry a source
docstring. Core does not reserve the names of equation lemmas generated in a
module imported with `import all`, so `docBlameThm` alone would report them
here. -/
@[env_linter disabled] public meta def rankDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if let some (fn, _) := Lean.Meta.declFromEqLikeName (← Lean.getEnv) declName then
        if ((← Lean.getConstInfo declName).type.find? (·.isConstOf fn)).isSome then return none
      docBlameThm.test declName }

#lint- docBlame rankDocBlameThm in HexRank

#lint- docBlame rankDocBlameThm in HexRankTheory
