/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Basic
public import HexRealAlgebraic.Roots

@[expose] public section

/-!
Lifting over canonical real algebraic samples.

A search sample is a prefix of canonical `RealAlgebraicNumber` coordinates.
Specializing a polynomial at a prefix of length `k` gives a univariate
polynomial in `x_k` with real algebraic coefficients; its real roots are the
stack boundaries of the next level. Rational prefixes and rational
specializations take exact rational and integer fast paths.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

/-- Canonical real algebraic numbers. -/
abbrev RAN := RealAlgebraicNumber

variable {n : Nat}

namespace Sample

/-- Rational coordinates, when every coordinate is rational. -/
def toRats? (s : Array RAN) : Option (Array Rat) := s.mapM RealAlgebraicNumber.toRat?

/-- Monomial value at a sample, with absent coordinates read as zero
(only used for polynomials whose level does not exceed the sample length). -/
def monoRat (s : Array Rat) (m : Mono n) : Rat :=
  (List.range n).foldl (fun acc i =>
    let e := m.toArray.getD i 0
    if e = 0 then acc else acc * (s.getD i 0) ^ e) 1

/-- Exact rational evaluation of a polynomial at a rational sample. -/
def evalRat (s : Array Rat) (p : Poly n) : Rat :=
  p.termsList.foldl (fun acc (m, c) => acc + c * monoRat s m) 0

/-- Monomial value at a canonical sample. -/
def monoRAN (s : Array RAN) (m : Mono n) : RAN :=
  (List.range n).foldl (fun acc i =>
    let e := m.toArray.getD i 0
    if e = 0 then acc else acc * (s.getD i 0) ^ e) 1

/-- Exact evaluation of a polynomial of level at most `s.size`. -/
def eval (s : Array RAN) (p : Poly n) : RAN :=
  match toRats? s with
  | some q => RealAlgebraicNumber.ofRat (evalRat q p)
  | none =>
    -- Group the rational part of each term before canonical arithmetic.
    p.termsList.foldl (fun acc (m, c) => acc + (c : RAN) * monoRAN s m) 0

/-- Sign of a polynomial of level at most `s.size` at the sample. -/
def sign (s : Array RAN) (p : Poly n) : Int := (eval s p).sign

end Sample

/-- The specialization of a polynomial at a prefix, as coefficients in the
next coordinate `x_k` (`k = s.size`), lowest degree first. -/
def specialize (s : Array RAN) (p : Poly n) : Array RAN :=
  (Poly.coeffsIn s.size p).map (Sample.eval s)

/-- Whether every specialized coefficient is zero. -/
def nullified (s : Array RAN) (p : Poly n) : Bool :=
  (specialize s p).all (· == 0)

/-- Clear denominators of rational coefficients. -/
def ratToZPoly (cs : Array Rat) : ZPoly :=
  let l := cs.foldl (fun acc q => Nat.lcm acc q.den) 1
  DensePoly.ofCoeffs (cs.map fun q => (q * (l : Rat)).num)

/-- Distinct real roots, increasing, of a specialized polynomial. The
nullified polynomial has no boundary and returns no roots. -/
def realRoots (cs : Array RAN) : Array RAN :=
  if cs.all (· == 0) then #[] else
  match cs.mapM RealAlgebraicNumber.toRat? with
  | some qs => ZPoly.realAlgebraicRoots (ratToZPoly qs)
  | none =>
    match (RealAlgebraicPoly.roots (RealAlgebraicPoly.ofArray cs)).finite? with
    | none => #[]
    | some rs => rs.map (·.root)

/-- Stack boundaries of polynomial `p` over the prefix `s`. -/
def rootsOver (s : Array RAN) (p : Poly n) : Array RAN :=
  realRoots (specialize s p)

/-- Horner evaluation of specialized coefficients at a point. -/
def evalUni (cs : Array RAN) (x : RAN) : RAN :=
  match x.toRat?, cs.mapM RealAlgebraicNumber.toRat? with
  | some q, some qs => RealAlgebraicNumber.ofRat (qs.foldr (fun c acc => acc * q + c) 0)
  | _, _ => cs.foldr (fun c acc => acc * x + c) 0

/-! # Rational sample points -/

/-- The simplest rational in the open interval `(lo, hi)` of nonnegative
`lo`; `hi = none` means `+∞`. Continued-fraction descent with fuel; on
exhaustion it returns the midpoint (or `lo + 1`), still strictly inside. -/
def simplestNonneg : Nat → Rat → Option Rat → Rat
  | 0, lo, none => lo + 1
  | 0, lo, some h => (lo + h) / 2
  | fuel + 1, lo, hi =>
    let f : Int := lo.floor
    let c : Rat := f + 1
    match hi with
    | none => c
    | some h =>
      if c < h then c else
      -- `f ≤ lo < h ≤ f + 1`; write `x = f + 1 / y` with `y > 1`.
      let lo' := 1 / (h - f)
      let hi' : Option Rat := if lo = f then none else some (1 / (lo - f))
      f + 1 / simplestNonneg fuel lo' hi'

/-- The simplest rational strictly between two rationals, or an unbounded
side. -/
def simplestBetween (lo hi : Option Rat) : Rat :=
  match lo, hi with
  | none, none => 0
  | none, some h => if 0 < h then 0 else -(simplestNonneg 64 (-h) none)
  | some l, none => if l < 0 then 0 else simplestNonneg 64 l none
  | some l, some h =>
    if l < 0 && 0 < h then 0
    else if 0 ≤ l then simplestNonneg 64 l (some h)
    else -(simplestNonneg 64 (-h) (some (-l)))

/-- Rational lower and upper bounds of a canonical number at a precision. -/
def ratBounds (a : RAN) (prec : Int) : Rat × Rat :=
  match a.toRat? with
  | some q => (q, q)
  | none =>
    let b := a.approxBall prec
    (b.re.toRat - b.radius.toRat, b.re.toRat + b.radius.toRat)

/-- An exact point strictly inside a gap with distinct finite ends. -/
def midpoint (lo hi : Option RAN) : RAN :=
  match lo, hi with
  | some l, some h => (l + h) * RealAlgebraicNumber.ofRat (1 / 2)
  | some l, none => l + 1
  | none, some h => h - 1
  | none, none => 0

/-- A simple rational strictly between two distinct canonical numbers, or an
unbounded side. Falls back to the exact midpoint if refinement to 16384 bits
does not separate the ends. -/
def ratBetween (lo hi : Option RAN) : RAN :=
  let rec go : Nat → Int → RAN
    | 0, _ => midpoint lo hi
    | fuel + 1, prec =>
      let l := lo.map fun a => (ratBounds a prec).2
      let h := hi.map fun a => (ratBounds a prec).1
      let ok := match l, h with
        | some l, some h => decide (l < h)
        | _, _ => true
      if ok then RealAlgebraicNumber.ofRat (simplestBetween l h)
      else go fuel (2 * prec)
  go 12 4

end Hex.Coverings
