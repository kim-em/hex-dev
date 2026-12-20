/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvHensel

public section

/-!
Deterministic Hensel-lifting inputs for the `hex-mv-hensel` benchmark
families.

Every input is built from known true factors: the target is their product,
the images and leading coefficients are read off those factors at the chosen
point, and the partial-fraction witness comes from the public `witnessOf?`.
The exponent is the least one whose modulus exceeds twice the largest shifted
factor coefficient, so a single `lift` reconstructs the factors. The
coefficient-size family instead starts at exponent one and lets `liftWith`
double it.

Construction happens in `prep` or in module initializers, outside every timed
region.
-/

namespace Hex.MvHenselBench

open Hex
open Hex.MvPoly
open Hex.MvHensel

abbrev P (n : Nat) := MvPoly n Int Mono.lex

/-- Tag for scientific targets left out of the merge-gated `verify` smoke. -/
def scheduledHardwareTag : String := "scheduled-hardware"

/-- Hash of an integer that sees every digit. `Hashable Int` reduces modulo
`2^64`, which would identify the coefficient-size rungs' large coefficients. -/
def intHash (c : Int) : UInt64 :=
  if c.natAbs < 2 ^ 62 then hash c else hash (toString c)

/-- Stable structural hash of a canonical sparse polynomial. -/
def checksum {n : Nat} {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p : MvPoly n Int cmp) : UInt64 :=
  p.termsList.foldl
    (fun acc term => mixHash (mixHash acc (hash term.1.toList)) (intHash term.2))
    0

/-- Hash of a lifting outcome: every lifted factor, or the failure tag. -/
def liftHash {n : Nat} : Except Failure (Cert n Mono.lex) → UInt64
  | .ok cert => cert.factors.foldl (fun acc f => mixHash acc (checksum f)) 1
  | .error _ => 0

def prime101 : ZMod64.Prime where
  m := 101
  bounds := { pPos := by omega, pLtR := by decide }
  prime := Hex.Nat.isPrimeTrial_isPrime (by decide)

instance {n : Nat} : Nonempty (Input n Mono.lex Mono.lex) :=
  ⟨{ setup := { main := 0, point := fun _ => 0, prime := prime101, exponent := 1 }
     target := 0, images := [], leading := [], witness := [] }⟩

instance {n : Nat} : Hashable (Input n Mono.lex Mono.lex) where
  hash inp := mixHash (checksum inp.target) (hash inp.setup.exponent)

/-- Largest absolute coefficient. -/
def maxAbs {n : Nat} (p : P n) : Nat :=
  p.termsList.foldl (fun acc term => max acc term.2.natAbs) 0

/-- Least `l ≥ 1` with `101 ^ l > 2 * bound`. -/
def exponentFor (bound : Nat) : Nat := Id.run do
  let mut l := 1
  let mut q := 101
  while q ≤ 2 * bound do
    l := l + 1
    q := q * 101
  return l

/-- The checked input whose true answer is `factors`, at main variable `0`.
`exponent = none` selects the exponent from the shifted factor coefficients. -/
def inputOf {n : Nat} (point : Fin n → Int) (exponent : Option Nat)
    (factors : List (P (n + 1))) : Input n Mono.lex Mono.lex :=
  let bound := factors.foldl
    (fun acc f => max acc (maxAbs (shift 0 point f))) 0
  let setup : Setup n :=
    { main := 0, point := point, prime := prime101,
      exponent := exponent.getD (exponentFor bound) }
  let images := factors.map (imageAt 0 Mono.lex point)
  let witness := match witnessOf? setup images with
    | some w => w
    | none => panic! "hex-mv-hensel bench: images are not coprime modulo 101"
  { setup := setup
    target := mvProduct factors
    images := images
    leading := factors.map (lcIn 0 Mono.lex)
    witness := witness }

def origin (n : Nat) : Fin n → Int := fun _ => 0

/-- Product of `1 + c * y_k` over the non-main variables, the dense
multilinear part used by the variable-count family. -/
def multilinear (n : Nat) (c : Int) : P (n + 1) :=
  (List.finRange n).foldl
    (fun acc k => acc * (1 + C c * X (Fin.succ k))) 1

/-! # Factor count

`r` factors `x² + (j+1)·x·y + y² + (j+1)` in `ℤ[x, y]`. Each factor has
main degree 2 and side degree 2, so the target has `d₁ = 2r` and `d_y = 2r`;
the images `x² + (j+1)` are distinct and coprime modulo 101. -/
def factorCountFactors (r : Nat) : List (P 2) :=
  (List.range r).map fun j =>
    let c : Int := Int.ofNat (j + 1)
    X 0 ^ 2 + C c * X 0 * X 1 + X 1 ^ 2 + C c

def factorCountInput (r : Nat) : Input 1 Mono.lex Mono.lex :=
  inputOf (origin 1) none (factorCountFactors r)

/-! # Factor count at a fixed target

The product of the eight factor-count quadratics, grouped into `r` blocks of
consecutive factors: `4+4`, `2+2+2+2`, `2+2+1+1+1+1` and eight singletons. The
target has `d₁ = d_y = 16` for every `r`, and one exponent serves all four
groupings, so only the number of factors changes. -/
def groupings : List (List Nat) :=
  [[4, 4], [2, 2, 2, 2], [2, 2, 1, 1, 1, 1], List.replicate 8 1]

/-- The factors of one grouping: each block's product, in order. -/
def groupedFactors (sizes : List Nat) : List (P 2) :=
  let fs := factorCountFactors 8
  (sizes.foldl (fun (acc : List (P 2) × Nat) k =>
      (acc.1 ++ [((fs.drop acc.2).take k).foldl (· * ·) 1], acc.2 + k))
    ([], 0)).1

/-- The exponent `inputOf` would pick for the grouping with the largest
shifted coefficient. -/
def groupedExponent : Nat :=
  exponentFor <| groupings.foldl (fun acc g =>
    (groupedFactors g).foldl (fun a f => max a (maxAbs (shift 0 (origin 1) f))) acc) 0

def groupedInput (sizes : List Nat) : Input 1 Mono.lex Mono.lex :=
  inputOf (origin 1) (some groupedExponent) (groupedFactors sizes)

/-! # Variable count

Two factors `x + ∏_k (1 + y_k)` and `x + 2 + ∏_k (1 - y_k)` in
`ℤ[x, y_1, …, y_{v-1}]`: dense multilinear in every non-main variable, so the
target has degree 2 in each and the dense box has `3^(v-1)` monomials. -/
def variableCountFactors (n : Nat) : List (P (n + 1)) :=
  [X 0 + multilinear n 1, X 0 + 2 + multilinear n (-1)]

def variableCountInput (n : Nat) : Input n Mono.lex Mono.lex :=
  inputOf (origin n) none (variableCountFactors n)

/-- Deterministic small coefficient in `[-9, 9]`. -/
def smallCoeff (salt k : Nat) : Int :=
  Int.ofNat ((k * 7919 + salt * 104729 + 13) % 19) - 9

/-- Monic dense univariate polynomial of degree `a` in `x`, embedded. -/
def denseMonic (a salt : Nat) : P 3 :=
  (List.range a).foldl (fun acc k => acc + C (smallCoeff salt k) * X 0 ^ k)
    (X 0 ^ a)

/-- Dense polynomial of degree `< a` in `x` with all coefficients `1`. -/
def denseOnes (a : Nat) : P 3 :=
  (List.range a).foldl (fun acc k => acc + X 0 ^ k) 0

/-! # Main-variable degree

Two factors in `ℤ[x, y, z]` of main degrees `a = ⌈d/2⌉` and `b = ⌊d/2⌋`,
dense in `x` and linear in `y` and `z`:
`m₁(x) + y·(1 + x + … + x^(a-1)) + z` and
`m₂(x) + z·(1 + x + … + x^(b-1)) + y`, with `m₁`, `m₂` monic dense with
coefficients in `[-9, 9]`. The non-main degree box of the target is fixed at
`3 × 3`, so only `d₁` grows. -/
def mainDegreeFactors (d : Nat) : List (P 3) :=
  let a := (d + 1) / 2
  let b := d / 2
  let y : P 3 := X 1
  let z : P 3 := X 2
  [denseMonic a 1 + y * denseOnes a + z, denseMonic b 2 + z * denseOnes b + y]

def mainDegreeInput (d : Nat) : Input 2 Mono.lex Mono.lex :=
  inputOf (origin 2) none (mainDegreeFactors d)

/-! # Coefficient size

The main-degree shape at `d₁ = 6` with every non-main coefficient multiplied
by `101^k`. The input starts at exponent one, so `liftWith` has to double the
exponent until `101^l` exceeds the coefficients: the final exponent is the
least power of two above `k`. -/
def coefficientFactors (k : Nat) : List (P 3) :=
  let s : Int := (101 : Int) ^ k
  let y : P 3 := X 1
  let z : P 3 := X 2
  [denseMonic 3 1 + C s * y * denseOnes 3 + C s * z,
   denseMonic 3 2 + C s * z * denseOnes 3 + C s * y]

def coefficientInput (k : Nat) : Input 2 Mono.lex Mono.lex :=
  inputOf (origin 2) (some 1) (coefficientFactors k)

/-! # Nonconstant leading coefficients

Two factors in `ℤ[x, y, z]` whose leading coefficients in `x` are the dense
boxes `(1 + y + z)^e` and `(2 + y - z)^e`, so `lcIn 0 f` has `O(e²)` terms. -/
def leadingFactors (e : Nat) : List (P 3) :=
  let x : P 3 := X 0
  let y : P 3 := X 1
  let z : P 3 := X 2
  [(1 + y + z) ^ e * x ^ 2 + y * x + z + 1,
   (2 + y - z) ^ e * x ^ 2 + z * x + y + 3]

def leadingInput (e : Nat) : Input 2 Mono.lex Mono.lex :=
  inputOf (origin 2) none (leadingFactors e)

/-! # Sparse target

`x + y^k + z^k + 1` and `x - y^k - z^k + 2` at the point `(1, 1)`. The
target has nine terms whatever `k` is, but shifting to the origin expands each
`y^k` into `k + 1` terms, so every intermediate is dense in the `k × k` box.
-/
def sparseFactors (k : Nat) : List (P 3) :=
  let x : P 3 := X 0
  let y : P 3 := X 1
  let z : P 3 := X 2
  [x + y ^ k + z ^ k + 1, x - y ^ k - z ^ k + 2]

def sparseInput (k : Nat) : Input 2 Mono.lex Mono.lex :=
  inputOf (fun _ => 1) none (sparseFactors k)

end Hex.MvHenselBench
