/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
public import HexNumberField.IntegerRoots
public section

/-! Certified coordinate probes and bounded refinement of selected roots. -/
namespace Hex.Interval

/-- Strict ordering certified by disjoint real-coordinate intervals. -/
@[expose] def realOrder? (a b : DyadicSquare) : Option Ordering :=
  if a.re + a.radiusHi < b.re - b.radiusHi then some .lt
  else if b.re + b.radiusHi < a.re - a.radiusHi then some .gt
  else none

/-- Disjoint imaginary-coordinate intervals certify incomparability. -/
@[expose] def imagApart (a b : DyadicSquare) : Bool :=
  decide (a.im + a.radiusHi < b.im - b.radiusHi) ||
    decide (b.im + b.radiusHi < a.im - a.radiusHi)

/-- A sound rejection of strict real-coordinate order, including touching endpoints. -/
@[expose] def notLt (a b : DyadicSquare) : Bool :=
  decide (b.re + b.radiusHi ≤ a.re - a.radiusHi)

/-- A sound rejection of non-strict real-coordinate order. -/
@[expose] def notLe (a b : DyadicSquare) : Bool :=
  decide (b.re + b.radiusHi < a.re - a.radiusHi)

/-- Probe stored squares first, then thread both representatives through a finite schedule.
`none` means inconclusive or failed refinement, never mathematical incomparability. -/
@[expose] def search {α : Type} {p q : ZPoly}
    (probe : DyadicSquare → DyadicSquare → Option α) :
    List (Int × Int) → RefinedIsolation p → RefinedIsolation q → Option α
  | targets, a, b =>
    match probe a.1.square b.1.square with
    | some result => some result
    | none => match targets with
      | [] => none
      | (pa, pb) :: rest => do
        let a' ← a.refineTo? pa
        let b' ← b.refineTo? pb
        search probe rest a'.1 b'.1

/-- Geometrically increasing targets, capped and structurally fueled. -/
@[expose] def targets (cap : Int) : Nat → Int → List (Int × Int)
  | 0, _ => []
  | fuel + 1, start =>
    let next := min cap (max (start + 1) (2 * start))
    (next, next) :: if next < cap then targets cap fuel next else []

/-- The target after the threaded refinements for target `t` produced the
refined squares `a` and `b`: the modelled precision one Newton–Kantorovich
refinement round reaches from the coarser of the two, `2·prec - 5`
(`chainLoss .nkThenPellet = 5`), at most `cap` and, when `t < cap`, at least
`t + 1`. The actual refinement certifies each step and may subdivide or fall
back, so the value only steers refinement. An uncapped doubling schedule asks
for `2t`, which from a refined square of precision `t > 0` needs at least two
modelled rounds. -/
@[expose] def nextTarget (cap t : Int) (a b : DyadicSquare) : Int :=
  min cap (max (t + 1) (2 * min a.prec b.prec - 5))

/-- Like `search`, with each target chosen from the precisions the previous
refinements reached (`nextTarget`), up to `cap`. `fuel` bounds the number of
rounds, each a pair of refinement calls that may themselves run several Newton
or subdivision steps. When the initial `t` is at most `cap`, every requested
target is at most `cap`: `nextTarget` keeps `t` at most `cap` and increases it
while `t < cap`. `none` means inconclusive or failed refinement. -/
@[expose] def searchTo {α : Type} {p q : ZPoly}
    (probe : DyadicSquare → DyadicSquare → Option α) (cap : Int) :
    Nat → Int → RefinedIsolation p → RefinedIsolation q → Option α
  | fuel, t, a, b =>
    match probe a.1.square b.1.square with
    | some result => some result
    | none => match fuel with
      | 0 => none
      | fuel + 1 => do
        let a' ← a.refineTo? t
        let b' ← b.refineTo? t
        if cap ≤ t then probe a'.1.1.square b'.1.1.square
        else searchTo probe cap fuel (nextTarget cap t a'.1.1.square b'.1.1.square) a'.1 b'.1

/-- Two modest extra-precision rounds for an otherwise exact fallback. -/
@[expose] def extra (a b : DyadicSquare) : List (Int × Int) :=
  [(a.prec + 16, b.prec + 16), (a.prec + 64, b.prec + 64)]

end Hex.Interval
