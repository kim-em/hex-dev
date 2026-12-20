/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Batteries.Linter
public import Mathlib.Tactic.Linter.Lint
import all HexRationalFn
import all HexRationalFn.Arithmetic
import all HexRationalFn.Basic
import all HexRationalFn.Cert
import all HexRationalFn.Derivative
import all HexRationalFn.Eval
import all HexRationalFn.Field
import all HexRationalFn.Map
import all HexRationalFn.Normalize
import all HexRationalFn.Rat
import all HexRationalFn.Split
import all HexRationalFnTheory
import all HexRationalFnTheory.Correspondence
import all HexRationalFnTheory.Eval

/-!
# Lint regression for the rational-function libraries

Docstrings of imported declarations are private module data, so this file
imports every linted module with `import all`; with a plain import every
imported declaration would appear undocumented.

The run covers the Mathlib-free library `HexRationalFn` and its theory
companion `HexRationalFnTheory`. Batteries' default linter set includes
`docBlame`; the theorem linter below makes theorem docstring coverage
build-enforced too.
-/

open Batteries Batteries.Linter in
/-- `docBlameThm`, excluding equation lemmas, which cannot carry a source
docstring. Core does not reserve the names of equation lemmas generated in a
module imported with `import all`, so `docBlameThm` alone would report them
here. -/
@[env_linter disabled] public meta def rationalFnDocBlameThm : Linter :=
  { docBlameThm with
    test := fun declName => do
      if let some (fn, _) := Lean.Meta.declFromEqLikeName (← Lean.getEnv) declName then
        if ((← Lean.getConstInfo declName).type.find? (·.isConstOf fn)).isSome then return none
      docBlameThm.test declName }

#lint- docBlame rationalFnDocBlameThm in HexRationalFn

#lint- docBlame rationalFnDocBlameThm in HexRationalFnTheory
