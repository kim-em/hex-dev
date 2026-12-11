/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Basic
public import HexMvGcd.Divide
public import HexResultant.Collins

@[expose] public section

/-!
Collins projection over multivariate integer coefficients.

The projection of a family in main variable `x_k` is `HexResultant`'s
`collinsProjectionWith` of the members' dense views in `x_k`: coefficients
of all reducta, and principal subresultant coefficients of each reductum
with its derivative and with every reductum. Its theory companion
identifies that list with Tau Ceti's `Finset.collinsProjection`.

Principal subresultant coefficients are determinants of the subresultant
coefficient matrix, computed here by fraction-free Bareiss elimination with
checked exact division.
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
    let some piv := (List.range' k (size - k)).find? (fun i => (a[i]!)[k]! != 0)
      | return some 0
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

/-- The determinant of a square coefficient matrix by `det`, falling back to
`HexResultant`'s Laplace determinant if an exact division fails (which a
correct elimination never produces). This is the determinant parameter of
`collinsProjectionWith`. -/
def detSquare {size : Nat} (M : SubresultantMinor.Square (Poly n) size) : Poly n :=
  match det ((Array.finRange size).map fun i => (Array.finRange size).map fun c => M i c) with
  | some d => d
  | none => SubresultantMinor.det M

/-- The `j`-th principal subresultant coefficient of the dense views `f` and
`g` at formal degrees `df` and `dg`: `HexResultant`'s `pscWith` with the
Bareiss determinant. -/
def psc (f g : DensePoly (Poly n)) (df dg j : Nat) : Poly n :=
  DensePoly.Subresultant.pscWith detSquare df dg j f g

end Poly

/-- Raw Collins projection of a family with respect to coordinate `k`:
`HexResultant`'s `collinsProjectionWith` of the dense views, with the
Bareiss determinant, normalized, without constants and duplicates, before
factoring. -/
def collinsRaw (k : Nat) (family : List (Poly n)) : List (Poly n) :=
  let views := (family.map Poly.normalize).eraseDups.map (Poly.toDense k)
  (DensePoly.collinsProjectionWith Poly.detSquare views).foldl (fun out p =>
    let q := Poly.normalize p
    if q = 0 || Poly.isConst q then out else insertNew out q) []

/-- Collins projection of a family with respect to coordinate `k`, stored as
normalized irreducible factors without duplicates. -/
def project (k : Nat) (family : List (Poly n)) : List (Poly n) :=
  factorSet (collinsRaw k family)

end Hex.Coverings
