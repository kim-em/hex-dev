/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Basic
public import HexMvGcd.Divide
public import HexResultant.SubresultantMinor

@[expose] public section

/-!
Collins projection over multivariate integer coefficients.

For a family `F` with main variable `x_k`, let `T` be the nonzero reducta of
its members. The Collins projection consists of the coefficients of every
`r ∈ T`, the principal subresultant coefficients `psc_j(r, r')` with the
derivative, and `psc_j(r, s)` for distinct `r, s ∈ T`, for `j` below the
smaller formal degree. The omitted indices give powers of leading
coefficients (`j = min`), zero (`r = s`), or a sign change (the reversed
pair), so their sign-invariance follows from the retained members.

Principal subresultant coefficients are determinants of the subresultant
matrix, computed here by fraction-free Bareiss elimination with checked exact
division. The search uses this producer only; certificates carry their own
checked projection witnesses.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

variable {n : Nat}

namespace Poly

/-- Fraction-free (Bareiss) determinant with checked exact division, or
`none` if an exact division fails (impossible for a correct elimination). -/
def det (m : Array (Array (Poly n))) : Option (Poly n) := Id.run do
  let size := m.size
  if size = 0 then return some 1
  let mut a := m
  let mut sign : Int := 1
  let mut prev : Poly n := 1
  for k in [0:size] do
    let mut piv := k
    while piv < size && (a[piv]!)[k]! = 0 do
      piv := piv + 1
    if piv = size then return some 0
    if piv ≠ k then
      let rk := a[k]!
      a := (a.set! k a[piv]!).set! piv rk
      sign := -sign
    let pk := (a[k]!)[k]!
    let rk := a[k]!
    for i in [k+1:size] do
      let ri := a[i]!
      let aik := ri[k]!
      let mut row := ri.set! k 0
      for j in [k+1:size] do
        match MvPoly.divExact? (pk * ri[j]! - aik * rk[j]!) prev with
        | some q => row := row.set! j q
        | none => return none
      a := a.set! i row
    prev := pk
  return some (MvPoly.C sign * (a[size-1]!)[size-1]!)

/-- Dense univariate view in coordinate `k`. -/
def toDense (k : Nat) (p : Poly n) : DensePoly (Poly n) := DensePoly.ofCoeffs (coeffsIn k p)

/-- The `j`-th principal subresultant coefficient of the dense views `f` and
`g` with formal degrees `df` and `dg`: the scalar minor
`coeffMinorAt df dg j j f g` of `HexResultant`, evaluated by fraction-free
elimination instead of Laplace expansion. -/
def psc (f g : DensePoly (Poly n)) (df dg j : Nat) : Option (Poly n) :=
  let size := (df - j) + (dg - j)
  let mat := DensePoly.Subresultant.coeffMatrixAt df dg j j f g
  det <| (Array.finRange size).map fun i => (Array.finRange size).map fun c => mat i c

end Poly

/-- Raw Collins projection of a family of level-`k + 1` polynomials with
respect to coordinate `k`, normalized and without duplicates, before
factoring; `none` if an exact division failed. -/
def collinsRaw (k : Nat) (family : List (Poly n)) : Option (List (Poly n)) := do
  let red := family.foldl (fun acc p => union acc (Poly.reductaIn k p)) []
  let red := (red.filter fun r => Poly.degIn k r ≥ 1).toArray
  let views := red.map fun r => (Poly.toDense k r, Poly.degIn k r)
  let mut out : List (Poly n) := []
  let add (out : List (Poly n)) (p : Poly n) : List (Poly n) :=
    let q := Poly.normalize p
    if q = 0 || Poly.isConst q then out else insertNew out q
  for r in red do
    for c in Poly.coeffsIn k r do
      out := add out c
  for a in [0:views.size] do
    let some (f, df) := views[a]? | none
    let f' := Poly.toDense k (Poly.derivIn k red[a]!)
    for j in [0:df - 1] do
      out := add out (← Poly.psc f f' df (df - 1) j)
    for b in [a+1:views.size] do
      let some (g, dg) := views[b]? | none
      for j in [0:min df dg] do
        out := add out (← Poly.psc f g df dg j)
  return out

/-- Collins projection of a family with respect to coordinate `k`, stored as
normalized irreducible factors without duplicates. -/
def project (k : Nat) (family : List (Poly n)) : Option (List (Poly n)) :=
  (collinsRaw k family).map factorSet

end Hex.Coverings
