/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

/-! The root of `HexRCFNative`, the precompiled closure of `HexRCF.DecisionCheck` and
`HexRCF.Tick`. It imports nothing: it exists so the library has a single root named
after it, which makes Lake load the library as a plugin, after the plugins it
depends on. The modules the library owns are listed by its `globs`. -/
