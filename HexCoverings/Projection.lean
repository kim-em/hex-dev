/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Basic
public import HexMvGcd.Divide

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

/-- Fraction-free determinant with checked exact division. A failed exact
division (impossible for a correct elimination) returns zero, so the producer
stays total. -/
def det (m : Array (Array (Poly n))) : Poly n := Id.run do
  let size := m.size
  if size = 0 then return 1
  let mut a := m
  let mut sign : Int := 1
  let mut prev : Poly n := 1
  for k in [0:size] do
    -- Find a nonzero pivot in column `k`.
    let mut piv := k
    while piv < size && (a[piv]!)[k]! = 0 do
      piv := piv + 1
    if piv = size then return 0
    if piv ≠ k then
      let rk := a[k]!
      a := (a.set! k a[piv]!).set! piv rk
      sign := -sign
    let pk := (a[k]!)[k]!
    for i in [k+1:size] do
      let ri := a[i]!
      let rk := a[k]!
      let aik := ri[k]!
      let mut row := ri
      for j in [k+1:size] do
        let num := pk * ri[j]! - aik * rk[j]!
        row := row.set! j ((MvPoly.divExact? num prev).getD 0)
      row := row.set! k 0
      a := a.set! i row
    prev := pk
  return MvPoly.C sign * (a[size-1]!)[size-1]!

/-- The `j`-th principal subresultant coefficient of `f` and `g` in
coordinate `k`, with formal degrees `df` and `dg`. Rows are the shifted
coefficient vectors `x^i f` (`i < dg - j`) and `x^i g` (`i < df - j`);
columns are degrees `df + dg - j - 1` down to `j`. Only its sign up to a
fixed factor matters to the search. -/
def psc (k : Nat) (f g : Poly n) (df dg j : Nat) : Poly n :=
  let cf := coeffsIn k f
  let cg := coeffsIn k g
  let size := df + dg - 2 * j
  let top := df + dg - j - 1
  let row (c : Array (Poly n)) (shift : Nat) : Array (Poly n) :=
    (Array.range size).map fun col =>
      let deg := top - col
      if deg < shift then 0 else c.getD (deg - shift) 0
  let rows := (Array.range (dg - j)).reverse.map (row cf ·) ++
    (Array.range (df - j)).reverse.map (row cg ·)
  det rows

end Poly

/-- Raw Collins projection of a family of level-`k + 1` polynomials with
respect to coordinate `k`, before factoring. -/
def collinsRaw (k : Nat) (family : List (Poly n)) : List (Poly n) := Id.run do
  let red := family.foldl (fun acc p => union acc (Poly.reductaIn k p)) []
  let red := red.filter fun r => Poly.degIn k r ≥ 1
  let mut out : List (Poly n) := []
  for r in red do
    for c in Poly.coeffsIn k r do
      out := c :: out
  let ra := red.toArray
  for a in [0:ra.size] do
    let r := ra[a]!
    let dr := Poly.degIn k r
    let r' := Poly.derivIn k r
    for j in [0:dr - 1] do
      out := Poly.psc k r r' dr (dr - 1) j :: out
    for b in [a+1:ra.size] do
      let s := ra[b]!
      let ds := Poly.degIn k s
      for j in [0:min dr ds] do
        out := Poly.psc k r s dr ds j :: out
  return out.reverse

/-- Collins projection of a family with respect to coordinate `k`, stored as
normalized irreducible factors without duplicates. -/
def project (k : Nat) (family : List (Poly n)) : List (Poly n) :=
  factorSet (collinsRaw k family)

end Hex.Coverings
