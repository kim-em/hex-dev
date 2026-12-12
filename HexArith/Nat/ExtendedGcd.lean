/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import Init.Data.Nat.ExtendedGcd -- deprecated_module: ignore

/-!
# Compatibility path for `Nat.extendedGcd`

`Nat.ExtendedGcdResult`, `Nat.extendedGcd` and its lemmas now live in core
(`Init.Data.Nat.ExtendedGcd`) under the same names, so this module only keeps
the published import path working. Importing it is unnecessary.
-/

deprecated_module "`Nat.extendedGcd` is provided by core; drop this import" (since := "2026-12-12")
