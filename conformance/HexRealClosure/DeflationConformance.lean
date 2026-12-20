/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.Deflation
public import HexRealClosure.Isolation
public import HexRealClosure.Bisection
public import HexRealClosure.BisectionFrontier
public import HexRealClosure.ZeroFactor
public import HexOrderedFn.Infinitesimal
public import Lean.Data.Json.Printer
public import Lean.Data.Json.FromToJson.Basic

public section

/-!
Emitter for the `real_closure_deflation` oracle (`hexrealclosure_deflation_conformance`):
deflation, splitting, frontier and bound-search results over the rationals and infinitesimal
stages.
-/

open Hex Hex.RealClosure

private def fraction (f : RationalFn Rat) : Lean.Json :=
  Lean.Json.mkObj [
    ("num", .arr (f.num.toArray.map fun a => .str (toString a))),
    ("den", .arr (f.den.toArray.map fun a => .str (toString a)))]

private def nestedFraction (f : RationalFn (RationalFn Rat)) : Lean.Json :=
  Lean.Json.mkObj [
    ("num", .arr (f.num.toArray.map fraction)),
    ("den", .arr (f.den.toArray.map fraction))]

private def emit {E : Type} [Zero E] [DecidableEq E] [One E]
    [Add E] [Sub E] [Mul E] (name : String) (depth : Nat)
    (encode : E → Lean.Json) (p : DensePoly E) (root : E) : IO Unit := do
  let result := deflate? p root
  IO.println (Lean.Json.mkObj [
    ("name", .str name), ("depth", Lean.toJson depth),
    ("coefficients", .arr (p.toArray.map encode)), ("root", encode root),
    ("quotient", (result.map fun d => .arr (d.quotient.toArray.map encode)).getD .null),
    ("remaining_at_root", (result.map fun d => encode (d.quotient.eval root)).getD .null)]).compress

private def emitRat := emit (E := Rat) (depth := 0) (encode := fun a => .str (toString a))

private def endpoint {E : Type} (encode : E → Lean.Json) : Endpoint E → Lean.Json
  | .finite a => Lean.Json.mkObj [("finite", encode a)]
  | .negInf => .str "-infinity"
  | .posInf => .str "+infinity"

private def emitSplit {E : Type} [Zero E] [DecidableEq E] [One E]
    [Add E] [Sub E] [Mul E] [Neg E] [NatCast E] [Inv E]
    (name : String) (depth : Nat) (encode : E → Lean.Json) (sign : E → Int)
    (p : DensePoly E) (lower upper : E) : IO Unit := do
  let point := Bisection.midpoint lower upper
  let result := Bisection.bisect? sign p lower upper
  let payload := result.map fun split => Lean.Json.mkObj [
    ("removed", (split.mode.removed.map encode).getD .null),
    ("active", .arr (split.mode.head.toArray.map encode)),
    ("left_head", .arr (split.left.head.toArray.map encode)),
    ("right_head", .arr (split.right.head.toArray.map encode)),
    ("left_lower", endpoint encode split.left.lower),
    ("left_upper", endpoint encode split.left.upper),
    ("right_lower", endpoint encode split.right.lower),
    ("right_upper", endpoint encode split.right.upper),
    ("left_count", Lean.toJson (Sturm.queryPrepared split.left 1)),
    ("right_count", Lean.toJson (Sturm.queryPrepared split.right 1))]
  IO.println (Lean.Json.mkObj [
    ("kind", .str "bisection"), ("name", .str name), ("depth", Lean.toJson depth),
    ("coefficients", .arr (p.toArray.map encode)), ("lower", encode lower),
    ("upper", encode upper), ("point", encode point),
    ("original_count", Lean.toJson (Sturm.query sign p 1 (.finite lower) (.finite upper))),
    ("result", payload.getD .null)]).compress

private def emitRatSplit := emitSplit (E := Rat) (depth := 0)
  (encode := fun a => .str (toString a)) (sign := Sturm.orderSign)

/-- The frontier's head, the head of its shared derivative chain, its cells
and emitted points, with `order` recording the position of each in the
frontier's item list. -/
private def frontierJson {E : Type} [Zero E] [DecidableEq E] [One E]
    [Add E] [Sub E] [Mul E] [Neg E] [NatCast E] [Inv E]
    {sign : E → Int} (encode : E → Lean.Json) (frontier : Bisection.Frontier sign) : Lean.Json :=
  Lean.Json.mkObj [
    ("active", .arr (frontier.head.toArray.map encode)),
    ("chain", .arr (frontier.chain.head.toArray.map encode)),
    ("removed", .arr (frontier.removed.toArray.map encode)),
    ("nodes", Lean.toJson frontier.nodes),
    ("cells", .arr (frontier.cells.toArray.map fun cell => Lean.Json.mkObj [
      ("lower", endpoint encode (.finite cell.lower)),
      ("upper", endpoint encode (.finite cell.upper)),
      ("count", Lean.toJson cell.count)])),
    ("order", .arr (frontier.items.toArray.map fun
      | .cell _ => .str "cell"
      | .point _ => .str "point"))]

private def emitFrontier {E : Type} [Zero E] [DecidableEq E] [One E]
    [Add E] [Sub E] [Mul E] [Neg E] [NatCast E] [Inv E]
    (name : String) (depth : Nat) (encode : E → Lean.Json) (sign : E → Int)
    (p : DensePoly E) (lower upper : E) : IO Unit := do
  let initial := Bisection.Frontier.prepare? sign p lower upper
  let result := initial.bind fun frontier => frontier.refine?
  let payload := result.map (frontierJson encode)
  IO.println (Lean.Json.mkObj [
    ("kind", .str "frontier"), ("name", .str name), ("depth", Lean.toJson depth),
    ("coefficients", .arr (p.toArray.map encode)), ("lower", encode lower), ("upper", encode upper),
    ("original_count", Lean.toJson (initial.bind fun frontier => frontier.cells.head?.map (·.count))),
    ("result", payload.getD .null)]).compress

private def emitRatFrontier := emitFrontier (E := Rat) (depth := 0)
  (encode := fun a => .str (toString a)) (sign := Sturm.orderSign)

private def emitSearch {E : Type} [Zero E] [DecidableEq E] [One E]
    [Add E] [Sub E] [Mul E] [Neg E] [NatCast E] [Inv E]
    (name : String) (depth : Nat) (encode : E → Lean.Json) (sign : E → Int)
    (p : DensePoly E) : IO Unit := do
  let result := Isolation.search? sign p
  let payload := result.map fun search => match search.route with
    | .whole whole => Lean.Json.mkObj [
      ("route", .str "whole"), ("head", .arr (whole.domain.head.toArray.map encode)),
      ("lower", endpoint encode whole.domain.lower), ("upper", endpoint encode whole.domain.upper),
      ("count", Lean.toJson (Sturm.queryPrepared whole.domain 1))]
    | .bounded bound frontier => Lean.Json.mkObj [
      ("route", .str "bounded"), ("bound", encode bound.value),
      ("frontier", frontierJson encode frontier)]
  IO.println (Lean.Json.mkObj [
    ("kind", .str "dispatch"), ("name", .str name), ("depth", Lean.toJson depth),
    ("coefficients", .arr (p.toArray.map encode)), ("result", payload.getD .null)]).compress

private def emitRatSearch := emitSearch (E := Rat) (depth := 0)
  (encode := fun a => .str (toString a)) (sign := Sturm.orderSign)
private def emitZero {E : Type} [Zero E] [DecidableEq E] [One E]
    [Add E] [Sub E] [Mul E] (name : String) (depth : Nat)
    (encode : E → Lean.Json) (p : DensePoly E) : IO Unit := do
  let result := ZeroFactor.remove p
  IO.println (Lean.Json.mkObj [
    ("kind", .str "zero-factor"), ("name", .str name), ("depth", Lean.toJson depth),
    ("coefficients", .arr (p.toArray.map encode)),
    ("cofactor", .arr (result.1.toArray.map encode)),
    ("multiplicity", Lean.toJson result.2)]).compress

private def emitZeroRat := emitZero (E := Rat) (depth := 0)
  (encode := fun a => .str (toString a))

def main : IO Unit := do
  emitRat "zero" 0 0
  emitRat "constant" (DensePoly.C 3) 0
  emitRat "not a root" (DensePoly.ofCoeffs #[-2, 0, 1]) 1
  emitRat "linear" (DensePoly.ofCoeffs #[0, 1]) 0
  emitRat "nonmonic fractional root" (DensePoly.ofCoeffs #[-2, 3]) (2 / 3)
  emitRat "negative leading coefficient" (DensePoly.ofCoeffs #[2, -3]) (2 / 3)
  emitRat "reducible nonmonic" ((DensePoly.ofCoeffs #[-2, 0, 1]) * linearFactor (3 : Rat) * DensePoly.C 5) 3
  emitRat "repeated root" (DensePoly.ofCoeffs #[1, -2, 1]) 1
  let epsilon : RationalFn Rat := RationalFn.X
  let close := linearFactor epsilon * linearFactor (2 * epsilon)
  emit "close roots" 1 fraction close epsilon
  emit "nonroot between close roots" 1 fraction close (epsilon / 2)
  emit "inverse infinitesimal" 1 fraction (linearFactor epsilon⁻¹ * linearFactor 3) epsilon⁻¹
  let delta : RationalFn (RationalFn Rat) := RationalFn.X
  let first : RationalFn (RationalFn Rat) := RationalFn.C epsilon
  let nested := linearFactor first * linearFactor delta
  emit "remove second infinitesimal" 2 nestedFraction nested delta
  emit "remove first infinitesimal" 2 nestedFraction nested first

  let x : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]
  let quadratic := x * x - DensePoly.C 2
  let cubic := quadratic * linearFactor (1 : Rat)
  emitRatSplit "split cubic root cut" (DensePoly.scale 3 cubic) 0 2
  emitRatSplit "split negative cubic" (DensePoly.scale (-3) cubic) 0 2
  emitRatSplit "split fractional cubic" (DensePoly.scale (1 / 2) cubic) 0 2
  emitRatSplit "split regular quadratic" quadratic 0 2
  emitRatSplit "split zero" 0 0 2
  emitRatSplit "split repeated root" (linearFactor (1 : Rat) * linearFactor 1) 0 2
  emitRatSplit "split reversed interval" quadratic 2 0
  emitRatSplit "split root endpoint" (linearFactor (1 : Rat) * linearFactor 3) 1 4
  emitRatSplit "split roots on both sides of root cut" cubic (-2) 4
  emitRatSplit "split roots on both sides of regular cut" quadratic (-2) 2
  emitRatSplit "split linear root to constant" (linearFactor (1 : Rat)) 0 2
  emitRatSplit "split constant" (DensePoly.C 3) 0 2
  let sign₁ := OrderedFn.Infinitesimal.sign OrderedFn.orderSign
  emitSplit "split close infinitesimal roots" 1 fraction sign₁ close 0 1
  emitSplit "split infinitesimal root cut" 1 fraction sign₁
    (linearFactor epsilon * linearFactor (3 * epsilon)) 0 (2 * epsilon)
  emitSplit "split inverse infinitesimal root" 1 fraction sign₁
    (linearFactor epsilon⁻¹ * linearFactor (3 * epsilon⁻¹)) 0 (2 * epsilon⁻¹)
  emitSplit "split infinitesimal root endpoint" 1 fraction sign₁ close epsilon 1
  emitSplit "split infinitesimal roots on both sides" 1 fraction sign₁
    (linearFactor epsilon * linearFactor (-epsilon)) (-1) 1
  let sign₂ := OrderedFn.Infinitesimal.sign sign₁
  emitSplit "split first infinitesimal root" 2 nestedFraction sign₂ nested 0 (2 * first)
  emitSplit "split second infinitesimal root" 2 nestedFraction sign₂
    (linearFactor delta * linearFactor (3 * delta)) 0 (2 * delta)
  emitSplit "split nested roots before fallback" 2 nestedFraction sign₂ nested 0 1
  emitSplit "split nested root endpoint" 2 nestedFraction sign₂ nested delta 1

  let pending := linearFactor (-3 : Rat) * linearFactor 1 * linearFactor 2 * linearFactor 3
  emitRatFrontier "frontier transport count-one cell" (DensePoly.scale 3 pending) (-4) 4
  emitRatFrontier "frontier negative scalar" (DensePoly.scale (-3) pending) (-4) 4
  emitRatFrontier "frontier fractional scalar" (DensePoly.scale (1 / 2) pending) (-4) 4
  emitRatFrontier "frontier cubic both sides" cubic (-2) 4
  emitFrontier "frontier close infinitesimal fallback" 1 fraction sign₁ close 0 1
  emitFrontier "frontier successive infinitesimal fallback" 2 nestedFraction sign₂ nested 0 1
  emitRatFrontier "frontier linear retained" (linearFactor (1 : Rat)) 0 2
  emitRatFrontier "frontier constant retained" (DensePoly.C 3) 0 2
  emitRatFrontier "frontier zero rejected" 0 0 2
  emitRatFrontier "frontier repeated root rejected" (linearFactor (1 : Rat) * linearFactor 1) 0 2
  emitRatFrontier "frontier reversed interval rejected" quadratic 2 0
  emitRatFrontier "frontier root endpoint rejected" pending (-3) 4

  emitRatFrontier "frontier two root cuts with pending zero cell"
    (linearFactor (0 : Rat) * linearFactor 1 * linearFactor 2 * linearFactor 3) (-4) 4
  emitFrontier "frontier root cut before exhausted fallback" 1 fraction sign₁
    (linearFactor (0 : RationalFn Rat) * close) (-1) 1

  emitRatFrontier "frontier transport multi-root pending cell"
    (linearFactor (-3 : Rat) * linearFactor (-2) * linearFactor (-1) *
      linearFactor 1 * linearFactor 2 * linearFactor 3) (-4) 4

  let dispatchCubic := linearFactor (0 : Rat) * linearFactor 1 * linearFactor 2
  emitRatSearch "dispatch bounded nonmonic" (DensePoly.scale 3 dispatchCubic)
  emitRatSearch "dispatch bounded negative scalar" (DensePoly.scale (-3) dispatchCubic)
  emitRatSearch "dispatch bounded fractional scalar" (DensePoly.scale (1 / 2) dispatchCubic)
  emitRatSearch "dispatch height rational root" (linearFactor (1000 : Rat))
  emitRatSearch "dispatch whole rational root" (DensePoly.ofCoeffs #[-1 / 2, (1 / 1000 : Rat)])
  emitRatSearch "dispatch constant" (DensePoly.C 3)
  emitRatSearch "dispatch zero rejected" 0
  emitRatSearch "dispatch repeated root rejected" (linearFactor (1 : Rat) * linearFactor 1)
  emitSearch "dispatch bounded close infinitesimals" 1 fraction sign₁ close
  emitSearch "dispatch height inverse infinitesimal" 1 fraction sign₁ (linearFactor epsilon⁻¹)
  emitSearch "dispatch height inverse second infinitesimal" 2 nestedFraction sign₂
    (linearFactor delta⁻¹)
  emitSearch "dispatch whole infinitesimal leading coefficient" 1 fraction sign₁
    (DensePoly.ofCoeffs #[-1, epsilon])
  emitSearch "dispatch whole second infinitesimal leading coefficient" 2 nestedFraction sign₂
    (DensePoly.ofCoeffs #[-1, delta])

  emitRatSearch "dispatch height negative scalar" (DensePoly.scale (-3) (linearFactor (1000 : Rat)))
  emitRatSearch "dispatch height root-free" (DensePoly.ofCoeffs #[1000000, 0, (1 : Rat)])
  emitRatSearch "dispatch whole negative scalar"
    (DensePoly.scale (-1 / 2000) (linearFactor (1000 : Rat)))
  emitRatSearch "dispatch whole root-free" (DensePoly.ofCoeffs #[1, 0, (1 / 1000000 : Rat)])
  emitRatSearch "dispatch whole repeated root rejected" (linearFactor (1000 : Rat) * linearFactor 1000)
  emitZeroRat "extract zero polynomial" 0
  emitZeroRat "extract positive constant" (DensePoly.C 3)
  emitZeroRat "extract negative constant" (DensePoly.C (-3))
  emitZeroRat "extract nonzero constant coefficient" (linearFactor (1 : Rat))
  emitZeroRat "extract pure power" (DensePoly.ofCoeffs #[0, 0, 0, 0, 0, 0, -5])
  let x : DensePoly Rat := DensePoly.ofCoeffs #[0, 1]
  emitZeroRat "extract mixed fractional scalar"
    (DensePoly.scale (-(3 / 2 : Rat)) (x * x *
      DensePoly.ofCoeffs #[-2, 0, 1] * linearFactor 3))
  let xe : DensePoly (RationalFn Rat) := DensePoly.ofCoeffs #[0, 1]
  emitZero "extract infinitesimal scalar" 1 fraction
    (DensePoly.scale epsilon (xe * xe * xe * linearFactor epsilon))
  let xd : DensePoly (RationalFn (RationalFn Rat)) := DensePoly.ofCoeffs #[0, 1]
  emitZero "extract nested scalar" 2 nestedFraction
    (DensePoly.scale (-delta) (xd * xd * nested))
