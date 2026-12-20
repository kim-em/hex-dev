/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.Isolation
public import HexRealClosure.AlgebraicContext
public import HexOrderedFn.Infinitesimal
public meta import HexRealClosure.Isolation
public meta import HexRealClosure.AlgebraicContext
public meta import HexOrderedFn.Infinitesimal

/-!
Elaboration-time checks of root isolation: bounded inputs under scaling, the whole-line case,
and a root beyond every dyadic candidate that takes the coefficient-height bound.
-/

namespace Hex.RealClosure.Isolation.Tests

private def bounded (scalar : Rat) : Option (Array Bool) := do
  let p := DensePoly.scale scalar (linearFactor (0 : Rat) * linearFactor 1 * linearFactor 2)
  let search ← search? Sturm.orderSign p
  match search.route with
  | .whole _ => none
  | .bounded bound frontier =>
    return #[decide (bound.value = 8), decide (frontier.nodes = 3),
      decide (frontier.removed = [0, 2]), decide (frontier.head = DensePoly.scale scalar (linearFactor 1)),
      decide ((Bisection.select frontier.items).isNone)]

/-- info: some #[true, true, true, true, true] -/
#guard_msgs in
#eval bounded 3

/-- info: some #[true, true, true, true, true] -/
#guard_msgs in
#eval bounded (-3)

/-- info: some #[true, true, true, true, true] -/
#guard_msgs in
#eval bounded (1 / 2)

private def whole {E : Type} [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [Mul E]
    [NatCast E] [Neg E] [Inv E] (sign : E → Int) (p : DensePoly E) (expected : Int := 1) : Option (Array Bool) := do
  let search ← search? sign p
  match search.route with
  | .bounded _ _ => none
  | .whole whole =>
    return #[decide ((Bounds.find? sign p).isNone), decide (whole.domain.head = p),
      decide (whole.domain.lower = .negInf), decide (whole.domain.upper = .posInf),
      decide (Sturm.queryPrepared whole.domain 1 = expected)]

/-- info: some #[true, true, true, true, true] -/
#guard_msgs in
#eval whole Sturm.orderSign (DensePoly.ofCoeffs #[-1 / 2, (1 / 1000 : Rat)])

/-- A root beyond every dyadic candidate takes the coefficient-height candidate. -/
private def height {E : Type} [Zero E] [DecidableEq E] [One E] [Add E] [Sub E] [Mul E]
    [NatCast E] [Neg E] [Inv E] (sign : E → Int) (p : DensePoly E) : Option Bool := do
  let search ← search? sign p
  match search.route with
  | .whole _ => none
  | .bounded bound _ => return decide (bound.value = Bounds.height sign p)

/-- info: some true -/
#guard_msgs in
#eval height Sturm.orderSign (linearFactor (1000 : Rat))

private def epsilon : RationalFn Rat := RationalFn.X
private def sign₁ : RationalFn Rat → Int := OrderedFn.Infinitesimal.sign Sturm.orderSign

/-- info: some #[true, true, true, true, true] -/
#guard_msgs in
#eval whole sign₁ (DensePoly.ofCoeffs #[-1, epsilon])

/-- info: some true -/
#guard_msgs in
#eval height sign₁ (linearFactor epsilon⁻¹)

private def delta : RationalFn (RationalFn Rat) := RationalFn.X
private def sign₂ : RationalFn (RationalFn Rat) → Int := OrderedFn.Infinitesimal.sign sign₁

/-- info: some #[true, true, true, true, true] -/
#guard_msgs in
#eval whole sign₂ (DensePoly.ofCoeffs #[-1, delta])

/-- info: some true -/
#guard_msgs in
#eval height sign₂ (linearFactor delta⁻¹)

/-- info: true -/
#guard_msgs in
#eval (search? Sturm.orderSign (0 : DensePoly Rat)).isNone

/-- info: true -/
#guard_msgs in
#eval (search? Sturm.orderSign (linearFactor (1 : Rat) * linearFactor 1)).isNone

/-- info: some #[true, true, true, true, true] -/
#guard_msgs in
#eval whole Sturm.orderSign (DensePoly.scale (-1 / 2000) (linearFactor (1000 : Rat)))

/-- info: some #[true, true, true, true, true] -/
#guard_msgs in
#eval whole Sturm.orderSign (DensePoly.ofCoeffs #[1, 0, (1 / 1000000 : Rat)]) 0

/-- info: true -/
#guard_msgs in
#eval (search? Sturm.orderSign (linearFactor (1000 : Rat) * linearFactor 1000)).isNone

/-- Over `ℚ(√2)`, the coefficients of `(X - 1000√2)(X - 1000√2 - 1)` reject
every dyadic candidate, so the coefficient-height bound is used. Capped
bisection then leaves both roots in one cell. -/
private def towerHeight : Option (Array Bool) := do
  let x : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]
  let root ← SignDet.Descriptor.validate Sturm.orderSign (10378 : Nat)
    { context := 10378, head := x * x - 2, lower := .finite 1, upper := .finite 2,
      indices := [], signs := [] }
  let field := Algebraic.Context.adjoin root (fun q : Rat => q.den == 1)
  let c := Algebraic.Element.ofPoly (context := field) (DensePoly.C 1000 * x)
  let p : DensePoly (Algebraic.Element field) :=
    DensePoly.ofCoeffs #[-c, 1] * DensePoly.ofCoeffs #[-(c + 1), 1]
  let sign := Algebraic.Element.sign (context := field)
  let search ← search? sign p
  match search.route with
  | .whole _ => none
  | .bounded bound frontier =>
    return #[(List.range (2 * (p.natDegree + 1))).all
        (fun i => !Bounds.check sign p ((2 ^ (i + 1) : Nat))),
      decide (bound.value = Bounds.height sign p),
      decide (frontier.nodes = 2 * (p.natDegree + 1)),
      frontier.cells.any (fun cell => cell.count == 2)]

/-- info: some #[true, true, true, true] -/
#guard_msgs in
#eval towerHeight

end Hex.RealClosure.Isolation.Tests
