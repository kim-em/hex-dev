/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Kron

@[expose] public section

/-!
Resultants with optional subresultant-chain certificates.

`resultant w f g` is `Res(f, g)` as a kernel list. A witness `w` carries a certificate
(`Hex.Coverings.Chain.Cert`) for the coefficient lists of the inputs and the representation the
kernel checks it in: at an integer point (`Hex.Coverings.Chain.Kron.check`) or in packed
monomials (`Hex.Coverings.Chain.check`). When the witness is missing or rejected the value is the
Laplace determinant, so the value is the same in every case (`resultant_eq`) and the witness
only chooses how it is computed.

`certify` chooses the representation (`preferPoint`) by comparing the size of the integers the
point gives (`Kron.Point.bits`, `W` times the product of the radices) with `squares`, a measure
of the monomial products the packed check performs: integers are faster for dense polynomials in
few variables, packed monomials for sparse ones in many.
-/

namespace Hex.Coverings.Chain

open Hex Hex.RealFormula

variable {k : Nat}

/-- `Res(f, g)` as a kernel list, by the Laplace determinant of the Sylvester matrix. -/
def laplace (f g : DensePoly (Poly k)) : KPoly :=
  MvPoly.Kernel.toList (Poly.psc f g f.natDegree g.natDegree 0)

/-- Equality of lists of kernel lists. -/
def eqLists : List KPoly → List KPoly → Bool
  | [], [] => true
  | a :: as, b :: bs => MvPoly.Kernel.beq a b && eqLists as bs
  | _, _ => false

/-- A chain certificate for `Res(f, g)` with the coefficient lists of `f` and `g`, checked at
`point` when it is given and in packed monomials otherwise. The kernel compares the lists with
the inputs' once and checks the certificate on the literal lists: it evaluates lazily, so a
certificate read against the computed coefficients would recompute them at every use. -/
structure Witness where
  f : List KPoly
  g : List KPoly
  cert : Cert
  point : Option Kron.Point := none
  deriving Repr, Inhabited

/-- Check the certificate of `w` for `Res(a, b)` in its representation. -/
def Witness.run (k : Nat) (w : Witness) (a b : List KPoly) : Option KPoly :=
  match w.point with
  | some pt => Kron.check k pt a b w.cert
  | none => check k a b w.cert

/-- `Res(f, g)` from the witness `w`, its certificate read for the inputs in order of decreasing
degree, or `none` when the lists are not the inputs' or the certificate is rejected.
Reading it for `(g, f)` contributes the sign `(-1)^(deg f · deg g)`. -/
def checkFor (w : Witness) (f g : DensePoly (Poly k)) : Option KPoly :=
  if !(eqLists (coeffLists f) w.f && eqLists (coeffLists g) w.g) then none
  else if w.g.length ≤ w.f.length then w.run k w.f w.g
  else (w.run k w.g w.f).map fun r =>
    if (w.f.length - 1) * (w.g.length - 1) % 2 == 0 then r else MvPoly.Kernel.neg r

/-- `Res(f, g)` as a kernel list, from a witness when one is given and its certificate is
accepted (`checkFor`), and otherwise by the Laplace determinant (`laplace`). The value is
`laplace f g` in every case (`resultant_eq`), so the witness only chooses how it is
computed. -/
def resultant : Option Witness → DensePoly (Poly k) → DensePoly (Poly k) → KPoly
  | none, f, g => laplace f g
  | some w, f, g =>
    match checkFor w f g with
    | some r => r
    | none => laplace f g

/-- `Σ t²` over the coefficients of the polynomials of a certificate's chain, `t` their numbers
of terms: a measure of the monomial products the packed check performs. -/
def squares (f g : List KPoly) (c : Cert) : Nat :=
  (([f, g, c.g₃] ++ c.steps.map (·.next)).flatten.map fun x => x.length * x.length).foldl
    (· + ·) 0

/-- Whether `certify` checks at the point `pt` rather than in packed monomials: when the
integers have at most `Kron.maxBits` bits and at most `2048` bits per unit of `squares`. Paired
kernel timings of both representations on resultants of a kissing-number instance's projection
put the crossover between `1204` and `3730` bits per unit (SPEC `hex-coverings`). -/
def preferPoint (pt : Kron.Point) (squares : Nat) : Bool :=
  Nat.ble pt.bits Kron.maxBits && Nat.ble pt.bits (2048 * squares)

/-- A witness for `Res(f, g)` that `checkFor` accepts, with the resultant it gives, or `none`
with the Laplace resultant when `produce`'s certificate is rejected (a constant input, or
exponents beyond the packing bounds). The certificate is checked at its point when
`preferPoint` says so, and in packed monomials otherwise or if the point rejects it. -/
def certify (f g : DensePoly (Poly k)) : Option Witness × KPoly :=
  let cf := coeffLists f
  let cg := coeffLists g
  let ordered := g.size ≤ f.size
  let cert := if ordered then produce f g else produce g f
  let packed : Witness := ⟨cf, cg, cert, none⟩
  let (a, b) := if ordered then (cf, cg) else (cg, cf)
  let pt := Kron.pointFor k a b cert
  let viaPacked := fun (_ : Unit) =>
    match checkFor packed f g with
    | some r => (some packed, r)
    | none => (none, laplace f g)
  if preferPoint pt (squares a b cert) then
    let w : Witness := { packed with point := some pt }
    match checkFor w f g with
    | some r => (some w, r)
    | none => viaPacked ()
  else viaPacked ()

end Hex.Coverings.Chain
