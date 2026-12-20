/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Batteries.Linter
public import Mathlib.Tactic.Linter.Lint
import all HexRealAlgebraic
import all HexRealAlgebraic.Basic
import all HexRealAlgebraic.Complex
import all HexRealAlgebraic.FieldSign
import all HexRealAlgebraic.Laws
import all HexRealAlgebraic.Norm
import all HexRealAlgebraic.Order
import all HexRealAlgebraic.Roots
import all HexRealAlgebraic.Ticked
import all HexRealAlgebraicTheory
import all HexRealAlgebraicTheory.Algebraic
import all HexRealAlgebraicTheory.Approx
import all HexRealAlgebraicTheory.Basic
import all HexRealAlgebraicTheory.Complex
import all HexRealAlgebraicTheory.Field
import all HexRealAlgebraicTheory.FieldSign
import all HexRealAlgebraicTheory.Instances
import all HexRealAlgebraicTheory.IntegerRoots
import all HexRealAlgebraicTheory.Laws
import all HexRealAlgebraicTheory.Norm
import all HexRealAlgebraicTheory.Order
import all HexRealAlgebraicTheory.Polynomial
import all HexRealAlgebraicTheory.Rational
import all HexRealAlgebraicTheory.RealClosed
import all HexRealAlgebraicTheory.Repr
import all HexRealAlgebraicTheory.Roots
import all HexRealAlgebraicTheory.Rounding
import all HexRealAlgebraicTheory.Sqrt

/-!
# Lint regression for the real algebraic number libraries

Docstrings of imported declarations are private module data, so this file
imports every linted module with `import all`; with a plain import every
imported declaration would appear undocumented.

The runs cover the Mathlib-free library `HexRealAlgebraic` and its companion
`HexRealAlgebraicTheory`. Batteries' default linter set includes `docBlame`;
`docBlameThm` makes theorem docstring coverage build-enforced too.
-/

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding equation lemmas, which cannot carry a source
docstring. Core does not reserve the names of equation lemmas generated in a
module imported with `import all`, so `docBlameThm` alone would report them
here. -/
@[env_linter disabled] public meta def realAlgebraicDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if let some (fn, _) := Lean.Meta.declFromEqLikeName (← Lean.getEnv) declName then
        if ((← Lean.getConstInfo declName).type.find? (·.isConstOf fn)).isSome then return none
      docBlameThm.test declName }

#lint- docBlame realAlgebraicDocBlameThm in HexRealAlgebraic

#lint- docBlame realAlgebraicDocBlameThm in HexRealAlgebraicTheory
