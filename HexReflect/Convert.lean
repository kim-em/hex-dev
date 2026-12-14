/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvPoly

@[expose] public section

/-!
Direct conversion of reflected commutative-ring syntax to `Hex.MvPoly`.

The conversion consumes `Lean.Grind.CommRing.Expr` directly. It normalizes
with `Expr.toPoly`, or with `Expr.toPolyC c` when characteristic evidence is
available, traverses the resulting `Lean.Grind.CommRing.Poly`, translates each
ordered variable and exponent to a `Hex.Mono n`, maps every integer
coefficient through the requested coefficient map, and builds the polynomial
with `Hex.MvPoly.ofTerms` under the requested monomial comparator. Every
variable bound is checked; an identifier outside the sealed size is reported
as `none` rather than reduced modulo the size.
-/

namespace Hex.Reflect

open Lean.Grind.CommRing

/-- Reflected commutative-ring syntax, shared with `Lean.Meta.Sym.Arith`. -/
abbrev RingExpr := Lean.Grind.CommRing.Expr

namespace RingExpr

/-- Number of reflected syntax nodes. -/
def size : RingExpr → Nat
  | .num _ | .natCast _ | .intCast _ | .var _ => 1
  | .neg a => size a + 1
  | .pow a _ => size a + 1
  | .add a b | .sub a b | .mul a b => size a + size b + 1

/-- `min (size e) cap`, visiting at most `cap` nodes. A shared reflected
value can have a tree size far larger than its memory footprint. -/
def sizeUpTo (cap : Nat) (e : RingExpr) : Nat :=
  go e 0
where
  go : RingExpr → Nat → Nat
    | e, acc =>
      if acc ≥ cap then cap else
      match e with
      | .num _ | .natCast _ | .intCast _ | .var _ => acc + 1
      | .neg a | .pow a _ => go a (acc + 1)
      | .add a b | .sub a b | .mul a b => go b (go a (acc + 1))

/-- Largest literal exponent. -/
def maxExponent : RingExpr → Nat
  | .num _ | .natCast _ | .intCast _ | .var _ => 0
  | .neg a => maxExponent a
  | .pow a k => Nat.max k (maxExponent a)
  | .add a b | .sub a b | .mul a b => Nat.max (maxExponent a) (maxExponent b)

/-- One more than the largest variable identifier, or zero without
variables. -/
def varBound : RingExpr → Nat
  | .num _ | .natCast _ | .intCast _ => 0
  | .var i => i + 1
  | .neg a => varBound a
  | .pow a _ => varBound a
  | .add a b | .sub a b | .mul a b => Nat.max (varBound a) (varBound b)

/-- `b ^ k` saturating at `cap`, without computing an intermediate value
larger than `cap * b`. -/
def satPow (cap b k : Nat) : Nat :=
  if b ≤ 1 then Nat.min b cap else go k 1
where
  go : Nat → Nat → Nat
    | 0, acc => acc
    | k + 1, acc => if acc ≥ cap then cap else go k (Nat.min (acc * b) cap)

/-- An upper bound on the number of monomials produced by expansion,
saturating at `cap`. Sums add term counts, products multiply them, and a
literal power raises the count to that power. -/
def termBound (cap : Nat) : RingExpr → Nat
  | .num _ | .natCast _ | .intCast _ | .var _ => Nat.min 1 cap
  | .neg a => termBound cap a
  | .pow a k => satPow cap (termBound cap a) k
  | .add a b | .sub a b => Nat.min (termBound cap a + termBound cap b) cap
  | .mul a b => Nat.min (termBound cap a * termBound cap b) cap

/-- An upper bound on the bit size of any coefficient produced by expansion,
saturating at `cap`. Collecting `t` like products grows a coefficient by
`⌈log2 t⌉` bits, nothing for a single term; this bound charges one bit per
addition, sums bits across products, and multiplies bits by a literal
exponent. -/
def coeffBitBound (cap : Nat) : RingExpr → Nat
  | .num k | .intCast k => Nat.min (Nat.log2 k.natAbs + 1) cap
  | .natCast k => Nat.min (Nat.log2 k + 1) cap
  | .var _ => Nat.min 1 cap
  | .neg a => coeffBitBound cap a
  | .pow a k => if k = 0 then Nat.min 1 cap
      else Nat.min ((coeffBitBound cap a + termBitGrowth cap a) * k) cap
  | .add a b | .sub a b => Nat.min (Nat.max (coeffBitBound cap a) (coeffBitBound cap b) + 1) cap
  | .mul a b => Nat.min (coeffBitBound cap a + coeffBitBound cap b + termBitGrowth cap a) cap
where
  /-- Extra bits from collecting up to `t = termBound` like monomials: a sum of
  `t` coefficients below `2 ^ b` is below `2 ^ (b + ⌈log2 t⌉)`. -/
  termBitGrowth (cap : Nat) (a : RingExpr) : Nat :=
    let t := termBound cap a
    if t ≤ 1 then 0 else Nat.log2 (t - 1) + 1

end RingExpr

/-- Translate an ordered Grind monomial into an exponent vector, checking
every variable against the sealed size `n`. -/
def monoOfMon? (n : Nat) : Mon → Option (Mono n)
  | .unit => some Mono.zero
  | .mult pw m =>
    if h : pw.x < n then
      (monoOfMon? n m).map fun rest => Mono.mul (Mono.scale pw.k (Mono.unit ⟨pw.x, h⟩)) rest
    else
      none

/-- Translate a Grind polynomial into a term list over exponent vectors,
checking every variable against the sealed size `n`. -/
def polyTerms? (n : Nat) : Poly → Option (List (Mono n × Int))
  | .num k => some (if k = 0 then [] else [(Mono.zero, k)])
  | .add k m p => do
    let mo ← monoOfMon? n m
    let rest ← polyTerms? n p
    return (mo, k) :: rest

/-- Normalize reflected syntax, modulo the characteristic when evidence is
available. -/
def normalize (char? : Option Nat) (e : RingExpr) : Poly :=
  match char? with
  | none => e.toPoly
  | some c => e.toPolyC c

/-- The term list of a reflected expression over a sealed environment of size
`n`. -/
def convertTerms? (n : Nat) (char? : Option Nat) (e : RingExpr) :
    Option (List (Mono n × Int)) :=
  polyTerms? n (normalize char? e)

/-- Build the polynomial from integer-coefficient terms through a coefficient
map, merging monomials that became equal and dropping coefficients mapped to
zero. -/
def ofIntTerms {n : Nat} {C : Type} [Zero C] [Add C] [BEq C] [LawfulBEq C]
    {cmp : Mono n → Mono n → Ordering} [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (ofInt : Int → C) (ts : List (Mono n × Int)) : MvPoly n C cmp :=
  MvPoly.ofTerms (ts.map fun t => (t.1, ofInt t.2))

/-- Direct conversion of reflected syntax to a polynomial over a sealed
environment of size `n`. -/
def convert? {C : Type} [Zero C] [Add C] [BEq C] [LawfulBEq C]
    (n : Nat) (char? : Option Nat) (cmp : Mono n → Mono n → Ordering)
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (ofInt : Int → C) (e : RingExpr) : Option (MvPoly n C cmp) :=
  (convertTerms? n char? e).map (ofIntTerms ofInt)

/-- The largest absolute coefficient of a term list, in bits. -/
def coefficientBits {n : Nat} (ts : List (Mono n × Int)) : Nat :=
  ts.foldl (fun acc t => Nat.max acc (Nat.log2 t.2.natAbs + 1)) 0


end Hex.Reflect
