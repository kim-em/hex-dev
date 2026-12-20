/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexMvGcd

public section

/-!
Deterministic input constructors for the `hex-mv-gcd` Phase 4 shape matrix.

Every constructor returns a fully materialized canonical sparse polynomial.
Benchmark registrations store those values in global references, keeping
construction outside the timed region.
-/

namespace Hex.MvGcdBench

/-- Tag for scientific targets that run on scheduled hardware rather than in
the merge-gated registration smoke check. -/
def scheduledHardwareTag : String :=
  "scheduled-hardware"

end Hex.MvGcdBench

namespace Hex.MvGcdBench.Families

open Hex
open Hex.MvPoly

abbrev P (n : Nat) (R : Type) [Zero R] := MvPoly n R Mono.lex

/-- Stable structural hash of a canonical sparse polynomial. -/
def checksum [Zero R] [Hashable R]
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp]
    (p : MvPoly n R cmp) : UInt64 :=
  p.termsList.foldl
    (fun acc term =>
      mixHash (mixHash acc (hash term.1.toList)) (hash term.2))
    0

instance [Zero R] [Hashable R]
    {cmp : Mono n → Mono n → Ordering}
    [Std.TransCmp cmp] [Std.LawfulEqCmp cmp] :
    Hashable (MvPoly n R cmp) where
  hash := checksum

/-- Every monomial in the arity-`n`, per-variable degree-`degree` box. -/
def denseBox [Lean.Grind.CommRing R] [DecidableEq R]
    [BEq R] [LawfulBEq R] [OfNat R 1]
    (n degree : Nat) : P n R :=
  let radix := degree + 1
  ofTerms <| (List.range (radix ^ n)).map fun encoded =>
    (Hex.Vector.ofFn' fun i => encoded / radix ^ i.val % radix, 1)

/-- A dense coprime pair: the right input differs from the left by one. -/
def denseCoprime [Lean.Grind.CommRing R] [DecidableEq R]
    [BEq R] [LawfulBEq R] [OfNat R 1]
    (n degree : Nat) : P n R × P n R :=
  let left := denseBox (R := R) n degree
  (left, left + 1)

/-- A high-degree pair with `n + 1` supported terms in each input. -/
def sparseCoprime (n degree : Nat) : P n Int × P n Int :=
  let left : P n Int := ofTerms <|
    (Mono.zero, 1) :: (List.finRange n).map fun axis =>
      (Hex.Vector.ofFn' fun i => if i = axis then degree + axis.val else 0,
        Int.ofNat (axis.val + 2))
  (left, left + 1)

/-- A dense coprime pair which cannot be discharged by the unit-difference or
one-step-remainder prepass.  Each side is a product of distinct primitive
linear factors, and the two factor sets are disjoint. -/
def denseRouteCoprime (n : Nat) : P n Int × P n Int :=
  let left := (List.finRange n).foldl
    (fun polynomial i =>
      polynomial * (X i + C (Int.ofNat (i.val + 1)))) 1
  let right := (List.finRange n).foldl
    (fun polynomial i =>
      polynomial * (X i + C (Int.ofNat (n + i.val + 2)))) 1
  (left, right)

/-- A high-degree, low-support coprime pair for the modular coprimality route.
The unequal exponent and coefficient patterns avoid the route-0 shortcuts. -/
def sparseRouteCoprime (n degree : Nat) : P n Int × P n Int :=
  let left : P n Int := ofTerms <|
    (Mono.zero, 1) :: (List.finRange n).map fun axis =>
      (Hex.Vector.ofFn' fun i =>
        if i = axis then degree + axis.val else 0,
        Int.ofNat (axis.val + 2))
  let right : P n Int := ofTerms <|
    (Mono.zero, 2) :: (List.finRange n).map fun axis =>
      (Hex.Vector.ofFn' fun i =>
        if i = axis then degree + 2 * axis.val + 1 else 0,
        Int.ofNat (2 * axis.val + 3))
  (left, right)

/-- A linear common factor involving every variable. -/
def commonFactor (n : Nat) : P n Int :=
  (List.finRange n).foldl
    (fun polynomial i => polynomial + C (Int.ofNat (i.val + 1)) * X i) 1

/-- High-degree, low-support inputs with a known linear common factor and
nonconsecutive coprime cofactors. -/
def sparseGcd (n degree : Nat) (hn : 0 < n := by omega) :
    P n Int × P n Int :=
  let sparse := (sparseCoprime n degree).1
  let common := commonFactor n
  let rightCofactor := X ⟨0, hn⟩ * sparse + 1
  (common * sparse, common * rightCofactor)

/-- High-degree, low-support inputs that cannot be discharged by the strict-
remainder prepass. The two cofactors differ by `x₀`, so their one-step
remainders still contain a nonunit factor even though their gcd is one. -/
def sparseGapGcd (n degree : Nat) (hn : 0 < n := by omega) :
    P n Int × P n Int :=
  let sparse := (sparseCoprime n degree).1
  let common := commonFactor n
  (common * sparse, common * (sparse + X ⟨0, hn⟩))

/-- Dense inputs with a known linear gcd and nonconsecutive coprime cofactors.
The right cofactor is `x₀ * left + 1`, so a direct Bézout identity exists
without triggering the unit-difference shortcut. -/
def denseGcd (n degree : Nat) (hn : 0 < n := by omega) :
    P n Int × P n Int :=
  let common := commonFactor n
  let leftCofactor := denseBox (R := Int) n degree
  let rightCofactor := X ⟨0, hn⟩ * leftCofactor + 1
  (common * leftCofactor, common * rightCofactor)

/-- The nonintegral common factor used by the rational family. -/
def rationalCommon (n : Nat) : P n Rat :=
  (List.finRange n).foldl
    (fun polynomial i =>
      polynomial + C ((Int.ofNat (i.val + 1) : Rat) / 2) * X i) 1

/-- The rational analogue of `denseGcd`, with nonintegral scalar content. -/
def rationalGcd (n degree : Nat) (hn : 0 < n := by omega) :
    P n Rat × P n Rat :=
  let common := rationalCommon n
  let leftCofactor := denseBox (R := Rat) n degree
  let rightCofactor := X ⟨0, hn⟩ * leftCofactor + 1
  (common * leftCofactor, common * rightCofactor)

/-- Bivariate PRS inputs whose nonmonic common factor and opposing large
coefficients expose intermediate coefficient swell. -/
def swellGcd (degree : Nat) : P 2 Int × P 2 Int :=
  let x : P 2 Int := X 0
  let y : P 2 Int := X 1
  let common := C 2 * x + y + 1
  (common * (x ^ degree + C 37 * y + 1),
    common * (x ^ (degree + 1) - C 41 * y + 2))

/-- Exact-division input with a small divisor and a dense large quotient. -/
def cofactorHeavy (degree : Nat) : P 2 Int × P 2 Int × P 2 Int :=
  let x : P 2 Int := X 0
  let y : P 2 Int := X 1
  let divisor := x + y + 1
  let quotient := denseBox (R := Int) 2 degree + x * y + 2
  (divisor * quotient, divisor, quotient)

/-- A nonconstant linear factor which involves every available variable. -/
def linearFactor (n salt : Nat) : P n Int :=
  (List.finRange n).foldl
    (fun polynomial i =>
      polynomial + C (Int.ofNat (salt + i.val + 1)) * X i)
    (C (Int.ofNat (salt + n + 1)))

/-- Product of distinct linear factors carrying the requested multiplicities. -/
def squarefreeShape (n : Nat) (multiplicities : List Nat) : P n Int :=
  (multiplicities.zipIdx).foldl
    (fun polynomial entry =>
      polynomial * linearFactor n (entry.2 + 1) ^ entry.1)
    1

/-- Five-variable multiplicity stress without the incidental dense expansion
of four factors which each involve every variable.  The first factor couples
the fifth variable to the first; the other three keep every requested
multiplicity distinct while all five variables remain active. -/
def squarefreeStress5 : P 5 Int :=
  let x0 : P 5 Int := X 0
  let x1 : P 5 Int := X 1
  let x2 : P 5 Int := X 2
  let x3 : P 5 Int := X 3
  let x4 : P 5 Int := X 4
  (x0 + x4 + 2) ^ 2 * (x1 + 3) ^ 3 *
    (x2 + 5) ^ 5 * (x3 + 7) ^ 7

/-- Deterministic small coefficient in `[-9, 9]`. -/
def smallCoeff (salt k : Nat) : Int :=
  Int.ofNat ((k * 7919 + salt * 104729 + 13) % 19) - 9

/-- A dense factor of degree `e` in each of `n + 1` variables: `x₀^e` plus
every monomial of the `[0, e]` box of `x₀`-degree below `e`, with
coefficients in `[-9, 9]`. The same factors as hex-mv-factor's bench. -/
def denseFactor (n e salt : Nat) : P (n + 1) Int :=
  let box := fun (code : Nat) =>
    (Hex.Vector.ofFn' fun i => code / (e + 1) ^ i.val % (e + 1) : Mono (n + 1))
  let lower := (List.range ((e + 1) ^ (n + 1))).filterMap fun code =>
    let m := box code
    if m.toList.head? = some e then none else some (m, smallCoeff salt code)
  ofTerms ((Hex.Vector.ofFn' fun i => if i.val = 0 then e else 0, 1) :: lower)

/-- `∏ f_j ^ m_j` for the dense factors `f_j = denseFactor n e (2j + 1)`, so
that `gcd(p, ∂₀p)` is the nontrivial `∏ f_j ^ (m_j - 1)`. -/
def repeated (n e : Nat) (multiplicities : List Nat) : P (n + 1) Int :=
  multiplicities.zipIdx.foldl
    (fun acc entry => acc * denseFactor n e (2 * entry.2 + 1) ^ entry.1) 1

end Hex.MvGcdBench.Families
