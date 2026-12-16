/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.AlgebraicContext
public meta import HexRealClosure.AlgebraicContext

/-!
# Query reduction and sign conformance checks

Checks the sign queries of `Context.adjoin` contexts at selected real roots: `queryPoly`,
`signPoly`, `signQuery`, `intervalSign?`, `singleSign?` and `rootCount`.

- **Oracle:** none (expected values are hand-computed signs at `√2`, `∛2` and `3/2`, and degrees of
  reduced polynomials)
- **Mode:** always
- **Covered operations:**
  - `Context.queryPoly`
  - `Context.signPoly`
  - `Context.signQuery`
  - `Context.intervalSign?`
  - `Context.singleSign?`
  - `Context.rootCount`
  - `Context.canReduce`
  - `Element.ofPoly`
- **Covered properties:**
  - `queryPoly` returns a polynomial of degree below the defining polynomial and sends its multiples
    to zero
  - `signPoly` agrees with `signQuery` after `queryPoly`
  - stored elements are reduced only when the defining polynomial is monic with integral
    coefficients
  - `intervalSign?` decides a linear query with no root in a finite isolating interval from its
    endpoint signs
  - `intervalSign?` decides a linear query crossing a one-root interval through `rootSide`: zero
    when the defining polynomial vanishes at the query's root, and otherwise by comparing its signs
    at that root and at the upper endpoint
  - a Thom-encoded root in a two-root interval falls back to the general sign determination
- **Covered edge cases:**
  - negative and fractional leading coefficients and a fractional cofactor root
  - constant queries
  - queries vanishing at an interval endpoint or at the selected root
  - the defining polynomial as query
  - a defining polynomial with a root outside the interval
-/

namespace Hex.RealClosure.Algebraic.QueryReductionTests

private def sample (scale cofactor : Rat) (odd : Bool := true) : Option (Array Bool) := do
  let x : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]
  let head := DensePoly.scale scale
    ((x * x - DensePoly.C 2) * (x - DensePoly.C cofactor))
  let descriptor ← SignDet.Descriptor.validate (Sturm.orderSign (E := Rat)) (7 : Nat)
    { context := 7, head, lower := .finite 1, upper := .finite 2, indices := [], signs := [] }
  let context := Context.adjoin descriptor (fun q => q.den == 1)
  let square := x * x
  let high := if odd then square * square * square * x else square * square * square
  let clean := scale == 1 && cofactor.den == 1
  let query := context.queryPoly high
  let stored := Element.ofPoly (context := context) high
  let multiple := head * square * square
  let unsigned := DensePoly.pseudoDiv high head
  return #[decide (query.natDegree < head.natDegree),
    decide (context.signPoly high = 1), decide (stored.sign = 1),
    decide (stored.polynomial.natDegree = if clean then 2 else if odd then 7 else 6),
    decide (context.queryPoly multiple = 0),
    decide ((Element.ofPoly (context := context) multiple) = 0),
    decide (context.queryPoly (DensePoly.C (-2)) = DensePoly.C (-2)),
    decide (context.signPoly (DensePoly.C (-2)) = -1),
    decide (context.queryPoly x = x),
    decide (context.signQuery unsigned.remainder = if scale < 0 && odd then -1 else 1),
    decide (context.canReduce = clean),
    !clean || decide (context.queryPoly stored.polynomial = stored.polynomial)]

/-- info: some #[true, true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval sample 3 3

/-- info: some #[true, true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval sample (-3) 3

/-- info: some #[true, true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval sample (1 / 2) 3

/-- info: some #[true, true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval sample 1 (1 / 2)

/-- info: some #[true, true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval sample (-3) 3 false

/-- info: some #[true, true, true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval sample 1 3

/-- Endpoint signs agree with the existing selected-sign producer, including
endpoint zeros, a crossing query and a canonical-zero defining equation. -/
private def endpointSample (scale : Rat) : Option (List (Option Int) × List Int × Bool) := do
  let x : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]
  let head := DensePoly.scale scale (x * x - DensePoly.C 2)
  let descriptor ← SignDet.Descriptor.validate (Sturm.orderSign (E := Rat)) (7 : Nat)
    { context := 7, head, lower := .finite 1, upper := .finite 2, indices := [], signs := [] }
  let context := Context.adjoin descriptor (fun q => q.den == 1)
  let queries := [x, -x, x - DensePoly.C 1, DensePoly.C 2 - x,
    x - DensePoly.C 2, DensePoly.C 1 - x, x - DensePoly.C (3 / 2),
    DensePoly.C (3 / 2) - x, x - DensePoly.C (4 / 3), DensePoly.C (4 / 3) - x, head]
  return (queries.map context.intervalSign?, queries.map context.signPoly,
    queries.all (fun p => context.signPoly p == context.signQuery (context.queryPoly p)))

#guard endpointSample 1 == some
  ([some 1, some (-1), some 1, some 1, some (-1), some (-1), some (-1),
      some 1, some 1, some (-1), none],
    [1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 0], true)
#guard endpointSample (-3) == some
  ([some 1, some (-1), some 1, some 1, some (-1), some (-1), some (-1),
      some 1, some 1, some (-1), none],
    [1, -1, 1, 1, -1, -1, -1, 1, 1, -1, 0], true)

/-- A crossing linear query in a count-one interval is decided by the defining
polynomial's sign at the query's root, including a root at that point, a
defining polynomial with roots outside the interval and a negative leading
coefficient. A many-root interval keeps the producer. -/
private def rootSideSample (head : DensePoly Rat) (lower upper : Rat) (p : DensePoly Rat) :
    Option (Option Int × Int × Bool) := do
  let descriptor ← SignDet.Descriptor.validate (Sturm.orderSign (E := Rat)) (7 : Nat)
    { context := 7, head, lower := .finite lower, upper := .finite upper,
      indices := [], signs := [] }
  let context := Context.adjoin descriptor (fun q => q.den == 1)
  return (context.intervalSign? p, context.signPoly p,
    context.signPoly p == context.signQuery (context.queryPoly p))

private def x : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]

#guard rootSideSample (x * x - DensePoly.C (9 / 4)) 1 2 (x - DensePoly.C (3 / 2)) ==
  some (some 0, 0, true)
#guard rootSideSample ((x * x - DensePoly.C 2) * (x - DensePoly.C 5)) 1 2
  (x - DensePoly.C (3 / 2)) == some (some (-1), -1, true)
#guard rootSideSample ((x * x - DensePoly.C 2) * (x - DensePoly.C 5)) 1 2
  (DensePoly.C 4 - DensePoly.C 3 * x) == some (some (-1), -1, true)
#guard rootSideSample (DensePoly.C (-1) * (x * x - DensePoly.C 2)) 1 2
  (x - DensePoly.C (7 / 5)) == some (some 1, 1, true)
#guard rootSideSample (x * x * x - DensePoly.C 2) 1 2 (x - DensePoly.C (5 / 4)) ==
  some (some 1, 1, true)
#guard rootSideSample (x * x * x - DensePoly.C 2) 1 2 (x - DensePoly.C (13 / 10)) ==
  some (some (-1), -1, true)

/-- A Thom-selected root in a two-root interval retains the BKR fallback. -/
private def manySample (chosen : Int) : Option (Bool × Int × Bool) := do
  let x : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]
  let descriptor ← SignDet.Descriptor.validate (Sturm.orderSign (E := Rat)) (7 : Nat)
    { context := 7, head := x * x - DensePoly.C 2,
      lower := .finite (-2), upper := .finite 2, indices := [1], signs := [chosen] }
  let context := Context.adjoin descriptor (fun q => q.den == 1)
  return ((context.singleSign? x).isNone, context.signPoly x,
    context.signPoly x == context.signQuery x)

#guard manySample 1 == some (true, 1, true)
#guard manySample (-1) == some (true, -1, true)


/-- Exercise the direct Sturm query on nonlinear and vanishing queries,
including nonempty Thom data and a many-root interval answered by endpoints. -/
private def scalarCases : Option (Array Bool) := do
  let x : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]
  let cubicHead := x * x * x - DensePoly.C 2
  let cubic ← SignDet.Descriptor.validate (Sturm.orderSign (E := Rat)) (7 : Nat)
    { context := 7, head := cubicHead, lower := .finite 1, upper := .finite 2,
      indices := [], signs := [] }
  let c := Context.adjoin cubic (fun q => q.den == 1)
  let quadratic := x * x - DensePoly.C (9 / 4)
  let factoredHead := (x * x - DensePoly.C 2) * (x - DensePoly.C 5)
  let factored ← SignDet.Descriptor.validate (Sturm.orderSign (E := Rat)) (7 : Nat)
    { context := 7, head := factoredHead, lower := .finite 1, upper := .finite 2,
      indices := [], signs := [] }
  let f := Context.adjoin factored (fun q => q.den == 1)
  let vanishing := x * x - DensePoly.C 2
  let many ← SignDet.Descriptor.validate (Sturm.orderSign (E := Rat)) (7 : Nat)
    { context := 7, head := x * x - DensePoly.C 2, lower := .finite (-2), upper := .finite 2,
      indices := [1], signs := [1] }
  let m := Context.adjoin many (fun q => q.den == 1)
  let positive := x + DensePoly.C 3
  let thom ← SignDet.Descriptor.validate (Sturm.orderSign (E := Rat)) (7 : Nat)
    { context := 7, head := x * x - DensePoly.C 2, lower := .finite 1, upper := .finite 2,
      indices := [1], signs := [1] }
  let t := Context.adjoin thom (fun q => q.den == 1)
  let crossing := x - DensePoly.C (3 / 2)
  return #[c.intervalSign? quadratic == none, c.singleSign? quadratic == some (-1),
    c.signPoly quadratic == c.signQuery quadratic, f.singleSign? vanishing == some 0,
    f.signPoly vanishing == 0, f.signPoly vanishing == f.signQuery vanishing,
    m.rootCount == some 2, m.intervalSign? positive == some 1,
    m.signPoly positive == m.signQuery positive, t.rootCount == some 1,
    t.singleSign? crossing == some (-1), t.signPoly crossing == t.signQuery crossing,
    c.signPoly (cubicHead + DensePoly.C 3) == 1,
    c.signPoly cubicHead == 0]

#guard scalarCases == some #[true, true, true, true, true, true, true,
  true, true, true, true, true, true, true]

end Hex.RealClosure.Algebraic.QueryReductionTests
