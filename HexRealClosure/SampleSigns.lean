/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.Sample

public section

/-!
# Infinitesimal sector samples

Infinitesimal sector samples computed at a root boundary.

The sign of `p` at `r+ε` is the sign of the first iterated derivative of `p`
that does not vanish at `r`. At `r-ε` it is multiplied by the parity of that
derivative's order. `Region.localSigns` uses these signs for every sector with
a finite root boundary. It evaluates only in that root's cached context, so a
bounded sector needs neither a midpoint nor a context holding both of its
boundaries. The companion proves that these signs agree with the ordinary
cell signs. -/

namespace Hex.RealClosure.Tower
variable {registry : BaseContext.Registry} {parent : Context registry}

/-- Scan iterated derivatives at the root for the first nonzero sign, with at
most `fuel` steps. Returns its derivative order and sign, or sign zero. -/
@[expose] def Root.scan (root : Root parent) : Nat → Nat → parent.Poly → Nat × Int
  | 0, k, _ => (k, 0)
  | fuel + 1, k, q =>
    let s := root.signAt q
    if s = 0 then root.scan fuel (k + 1) q.derivative else (k, s)

/-- The order and sign of the first iterated derivative of `p` that is
nonzero at the root. The zero polynomial gives sign zero. -/
@[expose] def Root.lowest (root : Root parent) (p : parent.Poly) : Nat × Int :=
  root.scan p.size 0 p

/-- The native sign of `p` at `r+ε`, where `r` is this root. -/
@[expose] def Root.rightSign (root : Root parent) (p : parent.Poly) : Int :=
  (root.lowest p).2

/-- The native sign of `p` at `r-ε`, where `r` is this root. -/
@[expose] def Root.leftSign (root : Root parent) (p : parent.Poly) : Int :=
  let lowest := root.lowest p
  if lowest.1 % 2 = 0 then lowest.2 else -lowest.2

namespace Sample

/-- Signs of a region's infinitesimal sample. A sector above a root boundary
uses `r+ε`, and the left ray uses `r-ε` below its upper boundary. Sections and
the whole line keep their ordinary samples.

These are the signs just inside the finite boundary. They are the signs of the
whole sector only when no polynomial has a root inside it, as for every cell
of `Sample.family polynomials`, which is the setting of the companion theorem. -/
@[expose] def Region.localSigns (region : Region parent) (polynomials : List parent.Poly) :
    List Int :=
  match region with
  | .between lower _ => polynomials.map lower.rightSign
  | .right lower => polynomials.map lower.rightSign
  | .left upper => polynomials.map upper.leftSign
  | .section root => (Region.section root).sample.signs polynomials
  | .whole => (Region.whole : Region parent).sample.signs polynomials

end Sample
end Hex.RealClosure.Tower
