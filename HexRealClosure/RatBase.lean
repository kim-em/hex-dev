/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.BaseContext

public section

/-!
# Infinitesimals over `ℚ` with the `RationalFn Rat` field

`Context.infinitesimal` returns a context whose carrier `RationalFn K` carries
the generic field instance, so tower arithmetic over it normalizes through the
generic field gcd. Over `ℚ`, `Context.infinitesimalRat` returns the same chain
at the `RationalFn.instFieldRat` instance, which is definitionally the generic
one (`RationalFn.instFieldRat_eq`) and whose compiled arithmetic computes that
gcd through the modular `ℤ[x]` gcd. Every value, sign and theorem is unchanged;
only the compiled field dictionary differs.
-/

namespace Hex.RealClosure.BaseContext

open OrderedFn

/-- Adjoin a positive infinitesimal over `ℚ` at the `RationalFn Rat` field instance. -/
@[expose] def Context.infinitesimalRat {registry : Registry} {sign : Rat → Int}
    (parent : Context registry Rat sign) :
    @Context registry (RationalFn Rat) RationalFn.instFieldRat _ (Infinitesimal.sign sign) :=
  parent.infinitesimal

/-- `Context.infinitesimalRat` retains the exact completed predecessor chain. -/
theorem Context.infinitesimalRat_chain {registry : Registry} {sign : Rat → Int}
    (parent : Context registry Rat sign) :
    parent.infinitesimalRat.chain = .infinitesimal parent.chain :=
  Context.infinitesimal_chain parent

/-- The infinitesimal itself in `Context.infinitesimalRat`. -/
@[expose] def Element.infinitesimalRat {registry : Registry} {sign : Rat → Int}
    (parent : Context registry Rat sign) : Element parent.infinitesimalRat :=
  ⟨RationalFn.X⟩

end Hex.RealClosure.BaseContext
