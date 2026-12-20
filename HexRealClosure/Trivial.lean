/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.CompleteRoots
public import HexRealClosure.Canonical

public section

/-!
# Generic rational root isolation converted to `RealAlgebraicNumber`

Over the trivial base field `Rat`, `Trivial.Rational.roots` runs the generic `Roots.roots` and
converts its output to the real-algebraic backend's `RealRootSet` through `canonical`, `entry` and
`output`, preserving order, multiplicities and the `all` case. `Trivial.Rational.compare` compares
converted roots with `RealAlgebraicNumber.compare`. These conversions support the theory-side
agreement theorem with the backend and differential tests; `polynomial` converts a rational
polynomial to a `RealAlgebraicPoly`.
-/

namespace Hex.RealClosure.Trivial.Rational

/-- The existing real-algebraic backend's coefficient representation for a
rational polynomial, including the zero polynomial. -/
@[expose] def polynomial (p : DensePoly Rat) : RealAlgebraicPoly :=
  RealAlgebraicPoly.ofArray (p.toArray.map RealAlgebraicNumber.ofRat)

/-- Convert one generic rational root using the existing selected-root
conversion; point roots retain their rational value. -/
@[expose] def canonical {context : Nat} :
    Isolation.Root (Sturm.orderSign : Rat → Int) context → RealAlgebraicNumber
  | .point q => RealAlgebraicNumber.ofRat q
  | .selected descriptor => Hex.RealClosure.Root.toCanonical descriptor

/-- Retain the exact multiplicity when converting one generic root entry. -/
@[expose] def entry {context : Nat} (root : Roots.Entry (Sturm.orderSign : Rat → Int) context) : RealRootCount :=
  ⟨canonical root.root, root.multiplicity, root.positive⟩

/-- Convert the complete generic output, retaining `all`, order and labels. On
`.error` it prints a diagnostic and returns `.all`. `Trivial.Rational.roots`
passes the output of `Roots.roots` at `Sturm.orderSign`, which is never
`.error` (`Roots.roots_success` with `roots?_ne_error`). -/
@[expose] def output {context : Nat} : Roots.Output (Sturm.orderSign : Rat → Int) context → RealRootSet
  | .all => .all
  | .finite entries => .finite ((entries.map entry).toArray)
  | .error error =>
    letI : Inhabited RealRootSet := ⟨.all⟩
    panic! s!"Trivial.Rational.output: internal error {repr error}"

/-- The generic rational route after conversion to the existing canonical
real-algebraic carrier, for the agreement theorem and differential tests.
The companion proves exact backend agreement. This route runs generic isolation
and repeats canonical root enumeration for each selected descriptor; use the existing
backend directly when this conversion is unnecessary. -/
@[expose] def roots (context : Nat) (p : DensePoly Rat) : RealRootSet :=
  output (Roots.roots Sturm.orderSign context p)

/-- Delegate comparison of converted roots to the existing real-algebraic
comparison. The companion identifies the generic checked comparison with it. -/
@[expose] def compare {context : Nat} (a b : Isolation.Root (Sturm.orderSign : Rat → Int) context) : Ordering :=
  RealAlgebraicNumber.compare (canonical a) (canonical b)

end Hex.RealClosure.Trivial.Rational
