/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRealClosure.Bounds
public import HexOrderedFn.Infinitesimal
public import Lean.Data.Json.Printer
public import Lean.Data.Json.FromToJson.Basic

public section

/-!
Emitter for the `real_closure_bounds` oracle (`hexrealclosure_bounds_conformance`): root bounds
over the rationals and over one and two infinitesimal stages.
-/

open Hex Hex.RealClosure

private def emit (name : String) (p : DensePoly Rat) : IO Unit := do
  let value := (Bounds.find? Sturm.orderSign p).map (fun b => b.value)
  IO.println (Lean.Json.mkObj [
    ("kind", .str "rational"), ("name", .str name),
    ("coefficients", .arr (p.toArray.map fun a => .str (toString a))),
    ("bound", value.map (fun a => .str (toString a)) |>.getD .null)]).compress

private def fraction (f : RationalFn Rat) : Lean.Json :=
  Lean.Json.mkObj [
    ("num", .arr (f.num.toArray.map fun a => .str (toString a))),
    ("den", .arr (f.den.toArray.map fun a => .str (toString a)))]

private def nestedFraction (f : RationalFn (RationalFn Rat)) : Lean.Json :=
  Lean.Json.mkObj [
    ("num", .arr (f.num.toArray.map fraction)),
    ("den", .arr (f.den.toArray.map fraction))]

private def emitInfinitesimal {E : Type} [Zero E] [DecidableEq E] [One E]
    [Neg E] [Sub E] [Mul E] [NatCast E] [Add E] (name : String) (depth : Nat)
    (encode : E → Lean.Json) (sign : E → Int) (p : DensePoly E) : IO Unit := do
  let value := (Bounds.find? sign p).map fun b => b.value
  IO.println (Lean.Json.mkObj [
    ("kind", .str "infinitesimal"), ("name", .str name),
    ("depth", Lean.toJson depth), ("coefficients", .arr (p.toArray.map encode)),
    ("bound", (value.map encode).getD .null)]).compress

def main : IO Unit := do
  emit "zero" 0
  emit "constant" (DensePoly.C (3 / 2))
  emit "sqrt two" (DensePoly.ofCoeffs #[-2, 0, 1])
  emit "negative leading coefficient" (DensePoly.ofCoeffs #[2, 0, -1])
  emit "nonmonic" (DensePoly.ofCoeffs #[-3, 0, 2])
  emit "fractional coefficients" (DensePoly.ofCoeffs #[3 / 7, -2 / 3, 5 / 4])
  emit "strict threshold" (DensePoly.ofCoeffs #[-3, 1])
  emit "last candidate" (DensePoly.ofCoeffs #[-14, 1])
  emit "height after last candidate" (DensePoly.ofCoeffs #[-15, 1])
  emit "height candidate" (DensePoly.ofCoeffs #[-1000, 2])
  emit "root beyond all candidates" (DensePoly.ofCoeffs #[-1 / 2, 1 / 1000])
  let epsilon : RationalFn Rat := RationalFn.X
  let firstSign := OrderedFn.Infinitesimal.sign Sturm.orderSign
  emitInfinitesimal "inverse infinitesimal" 1 fraction firstSign
    (DensePoly.ofCoeffs #[-epsilon⁻¹, 1])
  emitInfinitesimal "infinitesimal leading coefficient" 1 fraction firstSign
    (DensePoly.ofCoeffs #[-1, epsilon])
  let x : DensePoly (RationalFn Rat) := DensePoly.ofCoeffs #[0, 1]
  emitInfinitesimal "close roots" 1 fraction firstSign
    ((x - DensePoly.C epsilon) * (x - DensePoly.C (2 * epsilon)))
  -- The leading terms of `|a₀|` and `(B - 1)|a₁|` tie at `B = 2`; the
  -- infinitesimal term decides the strict test.
  emitInfinitesimal "leading tie below" 1 fraction firstSign
    (DensePoly.ofCoeffs #[-(1 - epsilon), 1])
  emitInfinitesimal "leading tie above" 1 fraction firstSign
    (DensePoly.ofCoeffs #[-(1 + epsilon), 1])
  let delta : RationalFn (RationalFn Rat) := RationalFn.X
  let sign := OrderedFn.Infinitesimal.sign (OrderedFn.Infinitesimal.sign Sturm.orderSign)
  let p : DensePoly (RationalFn (RationalFn Rat)) := DensePoly.ofCoeffs #[-delta⁻¹, 1]
  emitInfinitesimal "inverse second infinitesimal" 2 nestedFraction sign p
  emitInfinitesimal "second-level tie above" 2 nestedFraction sign
    (DensePoly.ofCoeffs #[-(1 + delta), 1])
  -- Leading coefficient `ε`, constant term `-(ε - δ/ε)`: the threshold is
  -- `2 - δ/ε²`, so the tie at `B = 2` is decided by the inner infinitesimal.
  let lifted : RationalFn (RationalFn Rat) := RationalFn.C epsilon
  emitInfinitesimal "mixed-depth tie below" 2 nestedFraction sign
    (DensePoly.ofCoeffs #[-(lifted - delta / lifted), lifted])
  emitInfinitesimal "zero polynomial" 1 fraction firstSign 0
  emitInfinitesimal "nested zero polynomial" 2 nestedFraction sign 0
