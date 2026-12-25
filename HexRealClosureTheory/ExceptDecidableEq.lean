/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Batteries.Data.Except

/-!
# Reducible decidable equality for `Except`

Batteries derives `DecidableEq (Except ε α)` but, since it moved to targeted
`@[expose]` attributes, no longer exposes the instance's body. Elaboration-time
`decide`, which RCF reflection and the codec conformance checks use on
`Except`-valued replays, then cannot reduce it. This module defines an exposed
copy that instance resolution prefers. Remove it once Batteries exposes its
instance again.
-/

@[expose] public section

/-- Decidable equality on `Except ε α` by cases on both constructors, with a body that
`decide` can reduce. -/
instance Except.instDecidableEqExposed {ε α : Type _} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error a, .error b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.error.inj e))
  | .ok a, .ok b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse (fun e => h (Except.ok.inj e))
  | .error _, .ok _ => isFalse (fun e => by cases e)
  | .ok _, .error _ => isFalse (fun e => by cases e)

end
