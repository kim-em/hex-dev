/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexRealAlgebraic
import HexRealAlgebraicTheory
import Batteries.Linter
import Mathlib.Tactic.Linter.Lint

/-!
# Lint regression for the real algebraic number libraries

This file intentionally uses legacy file syntax rather than `module`. Imported
docstring metadata is not available to the linter through module imports,
which would make every imported declaration appear undocumented.

The runs cover the Mathlib-free library `HexRealAlgebraic` and its companion
`HexRealAlgebraicTheory`. Batteries' default linter set includes `docBlame`;
`docBlameThm` makes theorem docstring coverage build-enforced too.
-/

#lint- docBlame docBlameThm in HexRealAlgebraic

#lint- docBlame docBlameThm in HexRealAlgebraicTheory
