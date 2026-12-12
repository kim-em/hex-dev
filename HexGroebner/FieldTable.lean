/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexGroebner.Coefficients

@[expose] public section

/-! Exponential, logarithm and Zech tables of small finite fields.

For a code arithmetic `C` of a field with `q` elements and a code `g` of a
generator of its multiplicative group, `Table.build C g` tabulates
`exp i = gⁱ` for `i < 2(q-1)` by repeated multiplication, the logarithm of
every nonzero code, the Zech logarithms `log (1 + gᵈ)` for `d < q - 1` and the
logarithm of `-1`. Products, sums and negations of codes then take a few table
lookups. The tables are trusted only after `Table.valid` has checked, with
`C`'s own arithmetic, that `g` is a code, that `g^(q-1) = 1` and that the
logarithm table inverts the exponential table on every nonzero code; then the
table arithmetic presents every field that `C` presents (see
`HexGroebnerTheory.Presentation.tabulate`). The generator search is untrusted.
`Table.of?` declines fields above `Table.limit` elements, where building the
tables costs more than it saves. Every definition here is structurally
recursive, so kernel replay of a certificate evaluates the tables too. -/

namespace Hex.Groebner
namespace Coefficients

/-- Exponential, logarithm and Zech tables of a field with `size` elements. -/
structure Table where
  size : Nat
  /-- `exp[i]` is the code of `gⁱ`, for `i < 2 (size - 1)`. -/
  exp : Array Nat
  /-- `log[a]` is the discrete logarithm of the nonzero code `a`. -/
  log : Array Nat
  /-- `zech[d]` is the logarithm of `1 + gᵈ`, or `size - 1` when it is zero. -/
  zech : Array Nat
  /-- The logarithm of `-1`. -/
  negOne : Nat
  deriving Inhabited

namespace Table

variable (T : Table)

/-- Code product by logarithms. -/
@[inline] def mul (a b : Nat) : Nat :=
  if a == 0 || b == 0 then 0 else T.exp.getD (T.log.getD a 0 + T.log.getD b 0) 0

/-- Code sum by Zech logarithms: `gᵃ + gᵇ = gᵃ (1 + gᵇ⁻ᵃ)`. -/
@[inline] def add (a b : Nat) : Nat :=
  if a == 0 then b else if b == 0 then a else
    let m := T.size - 1
    let la := T.log.getD a 0
    let lb := T.log.getD b 0
    let d := if la ≤ lb then lb - la else lb + m - la
    let z := T.zech.getD d m
    if z == m then 0 else T.exp.getD (la + z) 0

/-- Code negation: multiplication by `-1`. -/
@[inline] def neg (a : Nat) : Nat :=
  if a == 0 then 0 else T.exp.getD (T.log.getD a 0 + T.negOne) 0

/-- Code inverse of a nonzero code. Untrusted: only producers use it. -/
@[inline] def inv (a : Nat) : Nat :=
  let m := T.size - 1
  T.exp.getD ((m - T.log.getD a 0) % m) 0

/-- The table arithmetic. -/
def coefficients : Coefficients := .ops T.size T.add T.mul T.neg

/-- `[x, f x, f (f x), …]` with `n` entries. -/
def iterates (f : Nat → Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | x, n + 1 => x :: iterates f (f x) n

/-- Tables of `C` for the code `g`. -/
def build (C : Coefficients) (g : Nat) : Table :=
  let q := C.size
  let m := q - 1
  let exp := (iterates (fun x => C.mul x g) 1 (2 * m)).toArray
  let log := (List.range m).foldl (fun log i => log.set! (exp.getD i 0) i) (Array.replicate q 0)
  { size := q
    exp
    log
    zech := Array.ofFn (n := m) fun d =>
      let s := C.add 1 (exp.getD d.1 0)
      if s == 0 then m else log.getD s 0
    negOne := log.getD (C.neg 1) 0 }

/-- The checks that make `build C g` trustworthy: at least two elements, `g` a
code with `g^(q-1) = 1`, and every nonzero code `a` with a logarithm below
`q - 1` whose exponential is `a`. -/
def valid (C : Coefficients) (g : Nat) (T : Table) : Bool :=
  let m := C.size - 1
  2 ≤ C.size && g < C.size && T.exp.getD m 0 == 1 &&
    (List.range m).all fun i =>
      T.log.getD (i + 1) 0 < m && T.exp.getD (T.log.getD (i + 1) 0) 0 == i + 1

/-- Square-and-multiply `result * base^e` with `C`'s product, in `fuel` steps. -/
def powerFrom (C : Coefficients) : Nat → Nat → Nat → Nat → Nat
  | 0, result, _, _ => result
  | fuel + 1, result, base, e =>
    if e == 0 then result
    else powerFrom C fuel (if e % 2 == 1 then C.mul result base else result) (C.mul base base)
      (e / 2)

/-- Square-and-multiply power with `C`'s product. -/
def power (C : Coefficients) (g e : Nat) : Nat := powerFrom C (e.log2 + 1) 1 g e

/-- `m` with every factor `d` removed, in at most `fuel` divisions. -/
def strip (d : Nat) : Nat → Nat → Nat
  | 0, m => m
  | fuel + 1, m => if 1 < d && m % d == 0 && 0 < m then strip d fuel (m / d) else m

/-- Distinct prime factors of `m` at least `d`, by trial division with `fuel`
candidates. -/
def factorsFrom : Nat → Nat → Nat → List Nat
  | 0, _, m => if 1 < m then [m] else []
  | fuel + 1, d, m =>
    if m < d * d then (if 1 < m then [m] else [])
    else if m % d == 0 then d :: factorsFrom fuel (d + 1) (strip d m m)
    else factorsFrom fuel (d + 1) m

/-- Distinct prime factors by trial division. -/
def primeFactors (m : Nat) : List Nat := factorsFrom m 2 m

/-- A code of order `q - 1`, found by testing `g^((q-1)/r) ≠ 1` for every prime
`r ∣ q - 1`. Untrusted: `valid` decides whether the tables can be used. -/
def generator? (C : Coefficients) : Option Nat :=
  let m := C.size - 1
  let primes := primeFactors m
  (List.range' 1 m).find? fun g => primes.all fun r => power C g (m / r) != 1

/-- The largest field tabulated. -/
def limit : Nat := 4096

/-- Validated tables of `C`, for fields of at most `limit` elements. -/
def of? (C : Coefficients) : Option { T : Table // ∃ g, T = build C g ∧ valid C g T = true } :=
  if C.size ≤ limit then
    match generator? C with
    | none => none
    | some g =>
      let T := build C g
      if h : valid C g T = true then some ⟨T, g, rfl, h⟩ else none
  else none

end Table

/-- Table arithmetic for small fields when the tables validate, `C` itself
otherwise. -/
def tabulate (C : Coefficients) : Coefficients :=
  match Table.of? C with
  | some T => T.1.coefficients
  | none => C

end Coefficients
end Hex.Groebner
