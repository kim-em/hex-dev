/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

import HexCADTheory
import Batteries.Linter
import Mathlib.Tactic.Linter.Lint

/-!
# Lint regression for the CAD theory library

This file intentionally uses legacy file syntax rather than `module`. Imported
docstring metadata is not available to the linter through module imports,
which would make every imported declaration appear undocumented.

The run covers `HexCADTheory`. Batteries' default linter set includes `docBlame`;
adding `docBlameThm` makes theorem docstring coverage build-enforced too.
-/

#lint- docBlameThm in HexCADTheory
