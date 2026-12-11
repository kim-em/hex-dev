/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Projection

@[expose] public section

/-!
The complete projection set of a polynomial family, under Collins' or
McCallum's operator.

Coordinates are eliminated from the last to the first. Starting from the
normalized irreducible factors of the input, the factors with main variable
`x_k` are projected by `Hex.Coverings.project k`, and the resulting factors
are added to the levels below, for `k = N - 1, …, 1`. Level `k` of the result
holds the normalized irreducible factors with main variable `x_k`; a
cylindrical decomposition sign-invariant for every level is sign-invariant
for the input family.

The *augmented* projection (Hong 1990) also closes the factor sets of the
levels below a bound under differentiation in the main variable before they
are projected. By Thom's lemma the sign vectors of such a decomposition
distinguish its cells at those levels, so every union of cells there is
described by sign conditions on the projection factors.

McCallum's operator (McCallum 1998) is smaller: coefficients, discriminants
and pairwise resultants of the factors. It yields an order-invariant
decomposition provided each level is a squarefree basis and no projection
factor vanishes identically over a cell of positive dimension. `build`
refuses a level that is not a squarefree basis, the lifting refuses any
nullified factor, and `qe` then falls back to Collins.
-/

namespace Hex.CAD

open Hex Hex.RealFormula Hex.Coverings

variable {N : Nat}

/-- The projection operator. -/
inductive Operator where
  /-- Collins' operator: reducta coefficients and principal subresultant
  coefficients. Valid for every input. -/
  | collins
  /-- McCallum's operator: coefficients, discriminants and pairwise
  resultants. Valid when no projection factor is nullified over a cell of
  the decomposition, which the lifting checks. -/
  | mcCallum
  deriving DecidableEq, Repr, Inhabited

/-- Normalized irreducible projection factors, indexed by main variable:
`levels[k]` holds the factors of level `k + 1`. -/
structure Projection (N : Nat) where
  levels : Array (List (Poly N))
  operator : Operator := .collins
  deriving Inhabited

namespace Projection

/-- Factors with main variable `x_k`. -/
def level (P : Projection N) (k : Nat) : List (Poly N) := P.levels.getD k []

/-- Factors of levels `1, …, k`, lowest level first. -/
def below (P : Projection N) (k : Nat) : List (Poly N) :=
  (List.range k).flatMap P.level

/-- Number of factors at each level. -/
def sizes (P : Projection N) : List Nat := P.levels.toList.map List.length

/-- File each nonconstant normalized factor under its main variable. -/
def file (levels : Array (List (Poly N))) (fs : List (Poly N)) : Array (List (Poly N)) :=
  fs.foldl (fun acc f =>
    let l := Poly.level f
    if l = 0 then acc else acc.modify (l - 1) (insertNew · f)) levels

/-- File the factors of every successive derivative of `f` in `x_k`. -/
def fileDerivs (k : Nat) (levels : Array (List (Poly N))) (f : Poly N) :
    Array (List (Poly N)) := Id.run do
  let mut levels := levels
  let mut d := Poly.derivIn k f
  for _ in [0:Poly.degIn k f] do
    levels := file levels (Poly.factors d)
    d := Poly.derivIn k d
  return levels

/-- Close the factors with main variable `x_k` under taking the factors of
successive derivatives in `x_k`. A factor of a derivative of `f` has smaller
degree in `x_k` than `f`, so processing the degrees from the top down
reaches every factor created on the way. -/
def closeDeriv (k : Nat) (levels : Array (List (Poly N))) : Array (List (Poly N)) := Id.run do
  let mut levels := levels
  let maxDeg := (levels.getD k []).foldl (fun acc f => max acc (Poly.degIn k f)) 0
  for i in [0:maxDeg] do
    let d := maxDeg - i
    for f in (levels.getD k []).filter (Poly.degIn k · == d) do
      levels := fileDerivs k levels f
  return levels

/-- McCallum's projection of the factors `fam` of level `k + 1` (1998): the
coefficients in `x_k` of each factor, its discriminant and the resultants of
distinct factors, before factoring. McCallum's theorem needs a squarefree
basis, and the bounded factorizer may return coarse factors, so a zero
discriminant or resultant (a repeated or shared factor) gives `none`, as
does a failed exact division. -/
def mcCallumRaw (k : Nat) (fam : List (Poly N)) : Option (List (Poly N)) := do
  let views := fam.map fun f => (Poly.toDense k f, Poly.degIn k f)
  let mut out : List (Poly N) := fam.flatMap fun f => (Poly.coeffsIn k f).toList
  let mut rest := views
  for f in fam do
    let (vf, df) :: tl := rest | break
    rest := tl
    if df ≥ 2 then
      let r ← Poly.psc vf (Poly.toDense k (Poly.derivIn k f)) df (df - 1) 0
      if r = 0 then none
      out := r :: out
    for (vg, dg) in rest do
      let r ← Poly.psc vf vg df dg 0
      if r = 0 then none
      out := r :: out
  return out

/-- The projection set of `ps` under `op`, or `none` if an exact division of
the subresultant computation failed or, under McCallum's operator, a level
is not a squarefree basis. Levels below `augment` are closed under
differentiation before they are projected. -/
def build (ps : List (Poly N)) (augment : Nat := 0) (op : Operator := .collins) :
    Option (Projection N) := do
  let mut levels : Array (List (Poly N)) := file (Array.replicate N []) (factorSet ps)
  for i in [0:N] do
    let k := N - 1 - i
    if k < augment then levels := closeDeriv k levels
    if k = 0 then break
    let fam := levels.getD k []
    if fam.isEmpty then continue
    let proj ← match op with
      | .collins => project k fam
      | .mcCallum => (mcCallumRaw k fam).map factorSet
    levels := file levels proj
  return ⟨levels, op⟩

end Projection

end Hex.CAD
