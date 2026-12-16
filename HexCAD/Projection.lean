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

Lazard's operator (Lazard 1994, McCallum, Parusiński and Paunescu 2019)
keeps only the leading and trailing coefficients besides discriminants and
resultants, and needs no well-orientedness: a factor nullified over a sample
is replaced in the stack by its Lazard evaluation there. The resulting
decomposition is Lazard-valuation-invariant, hence sign-invariant, for every
squarefree basis.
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
  /-- Lazard's operator: leading and trailing coefficients, discriminants and
  pairwise resultants. Valid for every squarefree basis (McCallum,
  Parusiński and Paunescu 2019), with stacks over a sample cut at the roots
  of the factors' Lazard evaluations. -/
  | lazard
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

/-- File the factors of every successive derivative of `f` in `x_k`, running
`tick` before each factorization. -/
def fileDerivsM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat)
    (levels : Array (List (Poly N))) (f : Poly N) : m (Array (List (Poly N))) := do
  let mut levels := levels
  let mut d := Poly.derivIn k f
  for _ in [0:Poly.degIn k f] do
    tick
    levels := file levels (Poly.factors d)
    d := Poly.derivIn k d
  return levels

/-- File the factors of every successive derivative of `f` in `x_k`. -/
def fileDerivs (k : Nat) (levels : Array (List (Poly N))) (f : Poly N) :
    Array (List (Poly N)) :=
  Id.run (fileDerivsM (pure ()) k levels f)

/-- Close the factors with main variable `x_k` under taking the factors of
successive derivatives in `x_k`, running `tick` before each factorization. A
factor of a derivative of `f` has smaller degree in `x_k` than `f`, so
processing the degrees from the top down reaches every factor created on the
way. -/
def closeDerivM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat)
    (levels : Array (List (Poly N))) : m (Array (List (Poly N))) := do
  let mut levels := levels
  let maxDeg := (levels.getD k []).foldl (fun acc f => max acc (Poly.degIn k f)) 0
  for i in [0:maxDeg] do
    let d := maxDeg - i
    for f in (levels.getD k []).filter (Poly.degIn k · == d) do
      levels ← fileDerivsM tick k levels f
  return levels

/-- `closeDerivM` without interruption points. -/
def closeDeriv (k : Nat) (levels : Array (List (Poly N))) : Array (List (Poly N)) :=
  Id.run (closeDerivM (pure ()) k levels)

/-- Discriminants and pairwise resultants in `x_k` of the factors `fam`, or
`none` if one is zero, running `tick` before each determinant. Unlike
`discResM` it does not check that the factors are primitive: it is the projection of a
squarefree basis only for factors whose primitivity is established separately, as `buildM`'s
certified levels do with `primCertM`. -/
def resultantsM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (fam : List (Poly N)) :
    OptionT m (List (Poly N)) := do
  let views := fam.map fun f => (Poly.toDense k f, Poly.degIn k f)
  let mut out : List (Poly N) := []
  let mut rest := views
  for f in fam do
    let (vf, df) :: tl := rest | break
    rest := tl
    if df ≥ 2 then
      tick
      let r ← Poly.pscM tick vf (Poly.toDense k (Poly.derivIn k f)) df (df - 1) 0
      if r = 0 then failure
      out := r :: out
    for (vg, dg) in rest do
      tick
      let r ← Poly.pscM tick vf vg df dg 0
      if r = 0 then failure
      out := r :: out
  return out

/-- Discriminants and pairwise resultants in `x_k` of the factors `fam`, or
`none` if the factors are not a squarefree basis of primitive polynomials,
running `tick` before each content and determinant. The bounded factorizer may
return coarse factors: one with a repeated or shared factor of positive degree
in `x_k` has a zero discriminant or resultant, and one with a factor of degree
zero in `x_k` has a nonconstant content. -/
def discResM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (fam : List (Poly N)) :
    OptionT m (List (Poly N)) := do
  for f in fam do
    tick
    if !Poly.isConst (MvPoly.gcdList (Poly.coeffsIn k f).toList) then failure
  resultantsM tick k fam

/-- `discResM` without interruption points. -/
def discRes (k : Nat) (fam : List (Poly N)) : Option (List (Poly N)) :=
  Id.run (discResM (pure ()) k fam).run

/-- McCallum's projection of the factors `fam` of level `k + 1` (1998): the
coefficients in `x_k` of each factor and `discResM`, before factoring. -/
def mcCallumRawM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (fam : List (Poly N)) :
    OptionT m (List (Poly N)) := do
  return (← discResM tick k fam) ++ fam.flatMap (fun f => (Poly.coeffsIn k f).toList)

/-- McCallum's projection of the factors `fam` of level `k + 1` (1998): the
coefficients in `x_k` of each factor and `discRes`, before factoring. -/
def mcCallumRaw (k : Nat) (fam : List (Poly N)) : Option (List (Poly N)) :=
  Id.run (mcCallumRawM (pure ()) k fam).run

/-- The leading and trailing (lowest nonzero) coefficients in `x_k` of each factor in `fam`. -/
def lazardEnds (k : Nat) (fam : List (Poly N)) : List (Poly N) :=
  fam.flatMap fun f =>
    let cs := (Poly.coeffsIn k f).toList.filter (· != 0)
    cs.head?.toList ++ cs.getLast?.toList

/-- Lazard's projection of the factors `fam` of level `k + 1` (1994; proved
by McCallum, Parusiński and Paunescu 2019): the leading and trailing
(lowest nonzero) coefficients in `x_k` of each factor and `discResM`, before
factoring. -/
def lazardRawM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (fam : List (Poly N)) :
    OptionT m (List (Poly N)) := do
  return (← discResM tick k fam) ++ lazardEnds k fam

/-- Lazard's projection of the factors `fam` of level `k + 1` (1994; proved
by McCallum, Parusiński and Paunescu 2019): the leading and trailing
(lowest nonzero) coefficients in `x_k` of each factor and `discRes`, before
factoring. -/
def lazardRaw (k : Nat) (fam : List (Poly N)) : Option (List (Poly N)) :=
  Id.run (lazardRawM (pure ()) k fam).run

/-- Primitivity of `f` in `x_k`, certified one base variable at a time as the certificate
checker does (`Hex.CAD.Cert.primIn`): for each `x_j` with `j < k`, some nonzero coefficient is
free of `x_j`, or two have a nonzero resultant in `x_j`. Certified McCallum and Lazard levels
require it. With `maxDegree = some d`, a coefficient of degree above `d` in `x_j` is refused
before any resultant is computed, as the checker's replay bound does. `tick` runs before each
resultant and determinant minor. -/
def primCertM {m : Type → Type} [Monad m] (tick : m Unit) (k : Nat) (f : Poly N)
    (maxDegree : Option Nat := none) : m Bool := do
  let cs := (Poly.coeffsIn k f).toList.filter (· != 0)
  for j in List.range k do
    unless maxDegree.all fun d => cs.all (Poly.degIn j · ≤ d) do return false
    if cs.any (Poly.degIn j · == 0) then continue
    let mut found := false
    for (c, i) in cs.zipIdx do
      for c' in cs.drop (i + 1) do
        tick
        if (← Poly.pscM tick (Poly.toDense j c) (Poly.toDense j c') (Poly.degIn j c)
            (Poly.degIn j c') 0) != 0 then
          found := true
          break
      if found then break
    unless found do return false
  return true

/-- `primCertM` without interruption points. -/
def primCert (k : Nat) (f : Poly N) (maxDegree : Option Nat := none) : Bool :=
  Id.run (primCertM (pure ()) k f maxDegree)

/-- The projection set of `ps` under `op`, running `tick` before each level,
factorization and determinant. Under McCallum's or Lazard's operator it is
`none` when a level is not a squarefree basis; Collins' operator always
succeeds. With `certified`, a McCallum or Lazard level above the first is also
`none` unless every member satisfies `primCert`, checked before its
determinants are expanded. Levels below `augment` are closed under
differentiation before they are projected. With `maxDegree = some d` it is
also `none` as soon as a level has a member of degree above `d` in its main
variable, before that level's determinants are expanded. -/
def buildM {m : Type → Type} [Monad m] (tick : m Unit) (ps : List (Poly N))
    (augment : Nat := 0) (op : Operator := .collins) (maxDegree : Option Nat := none)
    (certified : Bool := false) : OptionT m (Projection N) := do
  let mut levels : Array (List (Poly N)) :=
    file (Array.replicate N []) (← factorSetM tick ps)
  for i in [0:N] do
    tick
    let k := N - 1 - i
    if k < augment then levels ← closeDerivM tick k levels
    let fam := levels.getD k []
    if let some d := maxDegree then
      if !(fam.all fun f => (Poly.coeffsIn k f).size ≤ d + 1) then failure
    if k = 0 then break
    if fam.isEmpty then continue
    if certified && op != .collins then
      for f in fam do
        unless ← primCertM tick k f maxDegree do failure
    let proj ← match op with
      | .collins => projectM tick k fam
      | .mcCallum | .lazard => do
        -- `primCertM` has certified primitivity, so the contents are not recomputed.
        let dr ← if certified then resultantsM tick k fam else discResM tick k fam
        let rest := if op = .lazard then lazardEnds k fam
          else fam.flatMap fun f => (Poly.coeffsIn k f).toList
        factorSetM tick (dr ++ rest)
    levels := file levels proj
  return ⟨levels, op⟩

/-- `buildM` without interruption points. -/
def build (ps : List (Poly N)) (augment : Nat := 0) (op : Operator := .collins)
    (maxDegree : Option Nat := none) (certified : Bool := false) : Option (Projection N) :=
  Id.run (buildM (pure ()) ps augment op maxDegree certified).run

end Projection

end Hex.CAD
