/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Projection

@[expose] public section

/-!
The complete Collins projection set of a polynomial family.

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
-/

namespace Hex.CAD

open Hex Hex.RealFormula Hex.Coverings

variable {N : Nat}

/-- Normalized irreducible projection factors, indexed by main variable:
`levels[k]` holds the factors of level `k + 1`. -/
structure Projection (N : Nat) where
  levels : Array (List (Poly N))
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
successive derivatives in `x_k`. Factors created on the way are closed too,
up to a fuel bound; the result is a projection set either way. -/
def closeDeriv (k : Nat) (levels : Array (List (Poly N))) : Array (List (Poly N)) := Id.run do
  let mut levels := levels
  let mut done : List (Poly N) := []
  let start := levels.getD k []
  let maxDeg := start.foldl (fun acc f => max acc (Poly.degIn k f)) 0
  for _ in [0:(start.length + 1) * (maxDeg + 1) * (maxDeg + 1)] do
    match (levels.getD k []).find? (!done.contains ·) with
    | none => break
    | some f =>
      done := f :: done
      levels := fileDerivs k levels f
  return levels

/-- The Collins projection set of `ps`, or `none` if an exact division of the
subresultant computation failed. Levels below `augment` are closed under
differentiation before they are projected. -/
def build (ps : List (Poly N)) (augment : Nat := 0) : Option (Projection N) := do
  let mut levels : Array (List (Poly N)) := file (Array.replicate N []) (factorSet ps)
  for i in [0:N] do
    let k := N - 1 - i
    if k < augment then levels := closeDeriv k levels
    if k = 0 then break
    let fam := levels.getD k []
    if fam.isEmpty then continue
    let proj ← project k fam
    levels := file levels proj
  return ⟨levels⟩

end Projection

end Hex.CAD
