/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Basic
public import HexResultant.Collins

@[expose] public section

/-!
Collins projection over multivariate integer coefficients.

The projection of a family in main variable `x_k` is `HexResultant`'s
`collinsProjectionWith` of the members' dense views in `x_k`: coefficients
of all reducta, and principal subresultant coefficients of each reductum
with its derivative and of each unordered pair of reducta. Its theory
companion identifies that list with Tau Ceti's `Finset.collinsProjection` up
to the sign of each member.

Principal subresultant coefficients are determinants of the subresultant
coefficient matrix, computed by `HexResultant`'s Laplace expansion. It is
structurally recursive, so the kernel reduces it during certificate replay.
A kernel-reducible fraction-free Bareiss elimination, with a fuel-bounded
exact quotient, is within 10% of Laplace in the kernel on the corpus
projections. On dense families it overtakes Laplace only from about `8 × 8`
matrices, where both take tens of seconds or more per family, so the search
bounds the determinant size by `Budget.detSize`. The comparison is the manual
driver `hexcoverings_det_bench`.
-/

namespace Hex.Coverings

open Hex Hex.RealFormula

variable {n : Nat}

namespace Poly

/-- Dense univariate view in coordinate `k`. -/
def toDense (k : Nat) (p : Poly n) : DensePoly (Poly n) := DensePoly.ofCoeffs (coeffsIn k p)

/-- The determinant of a square coefficient matrix by Laplace expansion. This is
the determinant parameter of `collinsProjectionWith`. -/
def detSquare {size : Nat} (M : SubresultantMinor.Square (Poly n) size) : Poly n :=
  SubresultantMinor.det M

/-- The `j`-th principal subresultant coefficient of the dense views `f` and
`g` at formal degrees `df` and `dg`: `HexResultant`'s `pscWith` with the
Laplace determinant. -/
def psc (f g : DensePoly (Poly n)) (df dg j : Nat) : Poly n :=
  DensePoly.Subresultant.pscWith detSquare df dg j f g

end Poly

/-- Raw Collins projection of a family with respect to coordinate `k`:
`HexResultant`'s `collinsProjectionWith` of the dense views, with the
Laplace determinant, normalized, without constants and duplicates, before
factoring. -/
def collinsRaw (k : Nat) (family : List (Poly n)) : List (Poly n) :=
  let views := (family.map Poly.normalize).eraseDups.map (Poly.toDense k)
  (DensePoly.collinsProjectionWith Poly.detSquare views).foldl (fun out p =>
    let q := Poly.normalize p
    if q = 0 || Poly.isConst q then out else insertNew out q) []

/-- Raw Collins cross terms of two polynomials with respect to coordinate `k`:
the principal subresultant coefficients of every reductum of `q` with every
reductum of `d`. Together with `collinsRaw k [q]` and `collinsRaw k [d]` they
make up `collinsRaw k [q, d]`, up to the sign of each member, since
`psc s r = ± psc r s`. Normalized, without constants and duplicates. -/
def crossRaw (k : Nat) (q d : Poly n) : List (Poly n) :=
  let tq := (DensePoly.reducta (Poly.toDense k (Poly.normalize q))).eraseDups
  let td := (DensePoly.reducta (Poly.toDense k (Poly.normalize d))).eraseDups
  (tq.flatMap fun r => td.flatMap fun s =>
    DensePoly.Subresultant.pscsWith Poly.detSquare r s).foldl (fun out p =>
    let p := Poly.normalize p
    if p = 0 || Poly.isConst p then out else insertNew out p) []

/-- Determinant work of the principal subresultant coefficients of reducta
pairs of degrees `(a, b)`: the number of determinants and the largest matrix
size, where the `j`-th coefficient is a determinant of size `a + b - 2 j`.
Pairs with a constant or zero reductum are not counted, although the
executable still evaluates them: their coefficients are powers of a single
coefficient, so the count is of the nontrivial determinants. -/
def pscWork (pairs : List (Nat × Nat)) : Nat × Nat :=
  pairs.foldl (fun (count, size) (a, b) =>
    if a = 0 || b = 0 then (count, size) else (count + min a b + 1, max size (a + b))) (0, 0)

/-- Degrees of the reducta of `p` in coordinate `k`, without duplicates
(the zero reductum and the constant reductum both have degree zero). -/
def reductaDegrees (k : Nat) (p : Poly n) : List Nat :=
  (DensePoly.reducta (Poly.toDense k (Poly.normalize p))).eraseDups.map (·.natDegree)

/-- Degree pairs `(a, b)` of each unordered pair of distinct positions of `ds`,
as `DensePoly.pairPscsWith` computes them; it lists self pairs in closed form. -/
def unorderedPairs : List Nat → List (Nat × Nat)
  | [] => []
  | a :: rest => rest.map (a, ·) ++ unorderedPairs rest

/-- Determinant work of `collinsRaw k [q]`: each reductum with its derivative,
and each unordered pair of reducta of `q`. -/
def singleWork (k : Nat) (q : Poly n) : Nat × Nat :=
  let ds := reductaDegrees k q
  pscWork (ds.map (fun a => (a, a - 1)) ++ unorderedPairs ds)

/-- Determinant work of `crossRaw k q d`. -/
def crossWork (k : Nat) (q d : Poly n) : Nat × Nat :=
  let dq := reductaDegrees k q
  let dd := reductaDegrees k d
  pscWork (dq.flatMap fun a => dd.map (a, ·))

/-- Determinant work of `collinsRaw k family`. -/
def collinsWork (k : Nat) (family : List (Poly n)) : Nat × Nat :=
  let views := (family.map Poly.normalize).eraseDups.map (Poly.toDense k)
  let ds := (views.flatMap DensePoly.reducta).eraseDups.map (·.natDegree)
  pscWork (ds.map (fun a => (a, a - 1)) ++ unorderedPairs ds)

/-- Collins projection of a family with respect to coordinate `k`, stored as
normalized irreducible factors without duplicates. -/
def project (k : Nat) (family : List (Poly n)) : List (Poly n) :=
  factorSet (collinsRaw k family)

end Hex.Coverings
