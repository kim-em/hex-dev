/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Lean
public import HexMvGcd.Divide
public import HexMvGcd.Instances
public import HexPolyZ.IntegerPolynomial
public import HexRealCoefficients.PolynomialBounds
public import HexCoverings
public meta import HexMvPoly.Basic
public meta import HexMvPoly.Mono
public meta import HexMvPoly.Operations
public meta import HexMvPoly.Ring
public meta import HexRealCoefficients.PolynomialBounds
public meta import HexCoverings.Projection
public meta import HexMvGcd.Instances
public meta import Lean
public meta import HexMvGcd.Divide
public meta import HexPolyZ.IntegerPolynomial
public meta import HexCoverings

public section

open Lean Meta

/-! # Ticked multivariate products and divisions

The monadic twins `MvPoly.mulM`, `MvPoly.divM` and `Mono.prodM`: heartbeats stop the first
two at a poll, and a counter in `StateM Nat` checks where each of the three ticks. -/

namespace Hex.RealTactic.Ticks

abbrev Poly := MvPoly 1 Rat Mono.lex

/-! Heartbeats stop a multivariate product and an exact division at a poll. `wideFactor`
has 2000 terms, so its square takes the dense branch of `MvPoly.mulM`, which polls before
each of the 2000 rows; dividing the square by `wideFactor` polls before each monomial of
the running remainder (`MvPoly.divM`). Under 1000 heartbeats each stops with the heartbeat
error named after the poll. -/

def wideFactor : Poly :=
  MvPoly.ofTerms ((List.range 2000).map fun k => (#v[k], ((k + 1 : Nat) : Rat)))

def productTick : MetaM Unit := Core.checkSystem "product"

/--
info: square: 3999 terms
---
info: (deterministic) timeout at `product`, maximum number of heartbeats (1000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
---
info: (deterministic) timeout at `product`, maximum number of heartbeats (1000) has been reached

Note: Use `set_option maxHeartbeats <num>` to set the limit.

Hint: Additional diagnostic information may be available using the `set_option diagnostics true` command.
-/
#guard_msgs in
run_meta do
  let p := wideFactor
  let square := p * p
  logInfo m!"square: {square.termCount} terms"
  for act in [(do let _ ← MvPoly.mulM productTick p p),
      (do let _ ← MvPoly.divM productTick square p)] do
    let init ← IO.getNumHeartbeats
    tryCatchRuntimeEx (do
      withTheReader Core.Context
        (fun c => { c with maxHeartbeats := 1000 * 1000, initHeartbeats := init }) act
      logInfo "completed") fun e => do logInfo e.toMessageData

/-- info: completed: true true -/
#guard_msgs in
run_meta do
  let p := wideFactor
  let square ← MvPoly.mulM productTick p p
  let q ← MvPoly.divM productTick square p
  logInfo m!"completed: {square == p * p} {q == p}"

/-! Tick counts, in `StateM Nat`: one per row of the dense branch, one per batch of 1024
products of the heap branch (and one more when the count is a multiple of 1024), one for a
single-term factor, one per monomial read by the division and one when it finds none left,
and one per multiplication of `Mono.prodM`. -/

def countTicks {α : Type} (act : StateM Nat PUnit → StateM Nat α) : α × Nat :=
  (act (modify (· + 1))).run 0

def denseFactor : Poly :=
  MvPoly.ofTerms ((List.range 40).map fun k => (#v[k], ((k + 1 : Nat) : Rat)))

def sparseFactor : Poly :=
  MvPoly.ofTerms ((List.range 40).map fun k => (#v[100 * k], ((k + 1 : Nat) : Rat)))

def monomialFactor : Poly :=
  MvPoly.ofTerms [(#v[3], 2)]

-- The dense branch: one tick per row of `denseFactor`.
#guard countTicks (fun t => MvPoly.mulM t denseFactor denseFactor) ==
  (denseFactor * denseFactor, 40)

-- The heap branch: 1600 products in two batches.
#guard countTicks (fun t => MvPoly.mulM t denseFactor sparseFactor) ==
  (denseFactor * sparseFactor, 2)

-- A single-term factor: one tick.
#guard countTicks (fun t => MvPoly.mulM t monomialFactor sparseFactor) ==
  (monomialFactor * sparseFactor, 1)

-- The division: one tick per monomial read, 1600 of them, and one at the end.
#guard countTicks (fun t => MvPoly.divM t (denseFactor * sparseFactor) sparseFactor) ==
  (denseFactor, 1601)

-- `2 ^ 5 * 3 ^ 3`: repeated squaring from `1` makes five multiplications for `2 ^ 5` and
-- four for `3 ^ 3`, and two more go into the accumulator.
#guard countTicks (fun t => Mono.prodM t (fun i : Fin 2 => ((i.val + 2 : Nat) : Rat)) #v[5, 3]) ==
  (864, 11)


/-! Tick counts of the square-free part (per Euclidean and elimination step of the rational
gcd and the exact division), of a chain pseudo-division whose coefficient products tick per
row (`positivePseudoDivWith` with `MvPoly.mulM`, against `positivePseudoDivM`'s one tick per
product), and of an enclosure sign (per term and per interval multiplication). -/

-- `(x - 1) ^ 2 * (x + 2)` has square-free part `(x - 1) * (x + 2)`.
#guard countTicks (fun t => ZPoly.squareFreeCoreM t (DensePoly.ofCoeffs #[2, -3, 0, 1])) ==
  (ZPoly.squareFreeCore (DensePoly.ofCoeffs #[2, -3, 0, 1]), 12)

#guard
  let prev : DensePoly Poly := DensePoly.ofCoeffs #[0, 1]
  let cur : DensePoly Poly := DensePoly.ofCoeffs #[denseFactor]
  let r := countTicks fun t => DensePoly.positivePseudoDivWith t (MvPoly.mulM t)
    (fun _ => pure (ULift.up 1)) prev cur
  let pure := DensePoly.positivePseudoDiv (fun _ => 1) prev cur
  r.1.multiplier == pure.multiplier && r.1.quotient == pure.quotient &&
    r.1.remainder == pure.remainder && r.2 == 95 &&
    (countTicks fun t => DensePoly.positivePseudoDivM t (fun _ => 1) prev cur).2 == 9

-- An odd pseudo-exponent with a negative leading coefficient runs the sign callback, which
-- ticks here, and negates the results.
#guard
  let x : Poly := MvPoly.ofTerms [(#v[1], 1)]
  let prev : DensePoly Poly := DensePoly.ofCoeffs #[1, x]
  let cur : DensePoly Poly := DensePoly.ofCoeffs #[x + 1, -x]
  let r := countTicks fun t => DensePoly.positivePseudoDivWith t (MvPoly.mulM t)
    (fun _ => do t; pure (ULift.up (-1))) prev cur
  let pure := DensePoly.positivePseudoDiv (fun _ => -1) prev cur
  r.1.multiplier == pure.multiplier && r.1.quotient == pure.quotient &&
    r.1.remainder == pure.remainder && r.2 == 16

-- Integer division with remainder: `2x` divides the term `2x` of `3x² + 2x + 1` and neither
-- of the others (one by its coefficient, one by its monomial), so the quotient is `1` and the
-- remainder `3x² + 1`; one tick per monomial read and one when none is left.
#guard
  let f : MvPoly 1 Int Mono.lex := MvPoly.ofTerms [(#v[2], 3), (#v[1], 2), (#v[0], 1)]
  let g : MvPoly 1 Int Mono.lex := MvPoly.ofTerms [(#v[1], 2)]
  countTicks (fun t => MvPoly.divModM t f g) == (MvPoly.divMod f g, 4) &&
    MvPoly.divMod f g == (1, MvPoly.ofTerms [(#v[2], 3), (#v[0], 1)])

#guard
  let bounds : Fin 1 → Hex.OrderedFn.Oracle.Bounds := fun _ => .singleton 2
  countTicks (fun t => Hex.RCF.RealCoefficients.PolynomialBounds.sign?M t bounds denseFactor) ==
    (Hex.RCF.RealCoefficients.PolynomialBounds.sign? bounds denseFactor, 357)

/-! Tick counts of Brown runs whose coefficient products and exact quotients tick
(`Coverings.pscsWithM`, `Poly.pscWithM`, `DensePoly.resultantM`), against the same values from
`pscsM` and `Poly.pscM`, which tick once per Brown step or, for a resultant, once before the
whole run. `brownF = x⁶ + y·x + z` and
`brownG = (y² + yz + z² + y + z + 1)·x² + x + 1` over `ℤ[y, z]`; the resultant in `y` of
`y² - 2` and `(t - y)² - 3` is `t⁴ - 10t² + 1`. -/

def brownTerm (a b : Nat) (c : Int) : Mono 2 × Int := (⟨#[a, b], rfl⟩, c)

def brownF : DensePoly (RealFormula.Poly 2) :=
  DensePoly.ofList ([MvPoly.ofTerms [brownTerm 0 1 1], MvPoly.ofTerms [brownTerm 1 0 1]] ++
    List.replicate 4 0 ++ [1])

def brownG : DensePoly (RealFormula.Poly 2) :=
  DensePoly.ofList [1, 1, MvPoly.ofTerms [brownTerm 2 0 1, brownTerm 1 1 1, brownTerm 0 2 1,
    brownTerm 1 0 1, brownTerm 0 1 1, brownTerm 0 0 1]]

#guard
  let w := countTicks fun t => Coverings.pscsWithM t brownF brownG
  let o := countTicks fun t => Coverings.pscsM t brownF brownG
  w.1 == o.1 && w.2 == 908 && o.2 == 3

-- At `j = 0` the resultant (in `Poly.pscM`, one tick before `resultantM`, which ticks
-- through its run), at `j = 1` a run stopped at degree 1, at `j = 2` the closed form
-- `lc(g)^4`, whose squarings tick in `Poly.pscWithM` and not at all in `Poly.pscM`.
#guard (List.range 3).map (fun j =>
    let w := countTicks fun t => Coverings.Poly.pscWithM t brownF brownG j
    (w.1 == Coverings.Poly.pscAt brownF brownG j, w.2,
      (countTicks fun t => Coverings.Poly.pscM t brownF brownG j).2)) ==
  [(true, 909, 55), (true, 262, 2), (true, 21, 0)]

-- Reversed inputs: the swap signs go through `MvPoly.mulM` too.
#guard
  let w := countTicks fun t => Coverings.pscsWithM t brownG brownF
  w.1 == (countTicks fun t => Coverings.pscsM t brownG brownF).1 && w.2 == 911 &&
    (countTicks fun t => Coverings.Poly.pscWithM t brownG brownF 0) ==
      (Coverings.Poly.pscAt brownG brownF 0, 910)

def linF : DensePoly (RealFormula.Poly 2) :=
  DensePoly.ofList [MvPoly.ofTerms [brownTerm 0 1 1], MvPoly.ofTerms [brownTerm 1 0 1]]

def linG : DensePoly (RealFormula.Poly 2) :=
  DensePoly.ofList [MvPoly.ofTerms [brownTerm 1 0 1, brownTerm 0 1 1], 1]

-- The `2 × 2` resultant of two linear views is a direct expansion: `Poly.pscM` does not tick,
-- `Poly.pscWithM` ticks in the products of `SubresultantMinor.detWith`.
#guard
  let w := countTicks fun t => Coverings.Poly.pscWithM t linF linG 0
  w == (Coverings.Poly.pscAt linF linG 0, 8) &&
    (countTicks fun t => Coverings.Poly.pscM t linF linG 0).2 == 0

-- A Collins projection's pairs, with the closed-form self pairs, in the order of `pairPscsM`.
#guard
  let w := countTicks fun t => Coverings.pairPscsWithM t [brownF, brownG, linG]
  let o := countTicks fun t => Coverings.pairPscsM t [brownF, brownG, linG]
  w.1 == o.1 && w.1.length == 19 && w.2 == 1024 && o.2 == 7

def eliminandF : DensePoly ZPoly := DensePoly.ofList [DensePoly.C (-2), 0, 1]

def eliminandG : DensePoly ZPoly :=
  DensePoly.ofList [DensePoly.ofList [-3, 0, 1], DensePoly.ofList [0, -2], 1]

#guard countTicks (fun t => DensePoly.resultantM t eliminandF eliminandG) ==
  (DensePoly.resultant eliminandF eliminandG, 78) &&
  DensePoly.resultant eliminandF eliminandG == DensePoly.ofList [1, 0, -10, 0, 1]

end Hex.RealTactic.Ticks
