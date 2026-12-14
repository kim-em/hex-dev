/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexResultant.SubresultantMinor

public section

/-!
The Collins projection of a finite family of dense polynomials.

For a list `F` of univariate polynomials over a coefficient ring `R`, with `T`
the list of all reducta (truncations) of members of `F`,
`collinsProjectionWith det F` lists

* every coefficient `r.coeff i`, `i ≤ r.natDegree`, of every `r ∈ T`;
* the principal subresultant coefficients of `r` and `r.derivative`;
* the principal subresultant coefficients of `r` and `s`, for each unordered
  pair `r, s ∈ T` (including `r = s`), in one order,

at the actual degrees of the polynomials involved and at every index from zero
through the smaller degree. Those of `r` with itself are listed in closed form
(`selfPscs`) rather than computed: below `deg r` the coefficient matrix has two
equal columns, and at `deg r` it is empty. Swapping `r` and `s` only changes the sign of a
principal subresultant coefficient (Tau Ceti's `Polynomial.psc_comm`), so up to
sign this is Tau Ceti's `Finset.collinsProjection`, with half of the
reductum-pair determinants;
repeated reducta are computed once, and zero and other repeated entries are
retained. The intended coefficient ring is a ring of polynomials in the
remaining variables.

A principal subresultant coefficient is the determinant of the coefficient
matrix `Subresultant.coeffMatrixAt m n j j f g`. The determinant algorithm is a
parameter: `collinsProjection` uses the dependency-free Laplace determinant
`SubresultantMinor.det`, which is correct but factorial; a caller with a
faster lawful determinant (for instance fraction-free Bareiss) passes it to
`collinsProjectionWith`.
-/

namespace Hex

universe u

namespace DensePoly

variable {R : Type u} [Zero R] [DecidableEq R]

/-- The reductum of `p` below `k`: the terms of `p` of degree strictly less
than `k`. -/
@[expose]
def reductum (p : DensePoly R) (k : Nat) : DensePoly R :=
  ofList ((List.range k).map p.coeff)

/-- Coefficients of a reductum are those of `p` below the cutoff, and zero from
the cutoff on. -/
@[simp, grind =]
theorem coeff_reductum (p : DensePoly R) (k i : Nat) :
    (p.reductum k).coeff i = if i < k then p.coeff i else Zero.zero := by
  unfold reductum
  rw [coeff_ofList]
  by_cases h : i < k
  · rw [ite_eq_left h]
    simp [h]
  · rw [ite_eq_right h]
    simp [h]

/-- All reducta of `p`: its truncations below `0, 1, …, natDegree p + 1`. The
list contains both the zero polynomial and `p` itself. -/
@[expose]
def reducta (p : DensePoly R) : List (DensePoly R) :=
  (List.range (p.natDegree + 2)).map p.reductum

namespace Subresultant

/-- The principal subresultant coefficient of `f` and `g` at formal degree
bounds `m, n` and index `j`, computed with the determinant algorithm `det`.
It is Tau Ceti's fixed-bound `psc f g m n j` only when `f.natDegree ≤ m`,
`g.natDegree ≤ n` and `j ≤ min m n`: the coefficient matrix reads every
stored coefficient, while Tau Ceti masks those above the bound. The
projection below only calls it at actual degrees. -/
@[expose]
def pscWith [One R] [Add R] [Sub R] [Mul R]
    (det : ∀ {k : Nat}, SubresultantMinor.Square R k → R)
    (m n j : Nat) (f g : DensePoly R) : R :=
  det (coeffMatrixAt m n j j f g)

/-- The principal subresultant coefficients of `f` and `g` at their actual
degrees, at every index from zero through the smaller degree. -/
@[expose]
def pscsWith [One R] [Add R] [Sub R] [Mul R]
    (det : ∀ {k : Nat}, SubresultantMinor.Square R k → R)
    (f g : DensePoly R) : List R :=
  (List.range (min f.natDegree g.natDegree + 1)).map fun j =>
    pscWith det f.natDegree g.natDegree j f g

end Subresultant

/-- The principal subresultant coefficients of `r` with itself at index
`0, …, deg r`, in closed form: `0` below the degree, where the coefficient
matrix has two equal columns, and `1`, the empty determinant, at it. A lawful
determinant computes the same list (`pscsWith_self`). -/
@[expose]
def selfPscs [One R] (r : DensePoly R) : List R :=
  List.replicate r.natDegree 0 ++ [1]

/-- The principal subresultant coefficients of `T[i]` and `T[j]` for each pair
of positions `i ≤ j`: each unordered pair of positions, self pairs included
(in closed form, `selfPscs`), once, in list order. Over a commutative ring
with a lawful `det` this is what `det` computes on every pair
(`pscsWith_self`); over other carriers, or with another `det`, the self pairs
need not be. -/
@[expose]
def pairPscsWith [One R] [Add R] [Sub R] [Mul R]
    (det : ∀ {k : Nat}, SubresultantMinor.Square R k → R) : List (DensePoly R) → List R
  | [] => []
  | r :: rest => selfPscs r ++ rest.flatMap (Subresultant.pscsWith det r) ++ pairPscsWith det rest

/-- The Collins projection of a finite family, with principal subresultant
coefficients computed by the determinant algorithm `det`. See the module
documentation for its members. -/
@[expose]
def collinsProjectionWith [One R] [Add R] [Sub R] [Mul R] [NatCast R]
    (det : ∀ {k : Nat}, SubresultantMinor.Square R k → R)
    (F : List (DensePoly R)) : List R :=
  let T := (F.flatMap reducta).eraseDups
  T.flatMap (fun r => (List.range (r.natDegree + 1)).map r.coeff) ++
    T.flatMap (fun r => Subresultant.pscsWith det r r.derivative) ++
    pairPscsWith det T

/-- The reference Collins projection, with principal subresultant coefficients
computed by the dependency-free Laplace determinant. Its cost is factorial in
the degrees; production callers pass a fast lawful determinant to
`collinsProjectionWith`. -/
@[expose]
def collinsProjection [One R] [Add R] [Sub R] [Mul R] [NatCast R]
    (F : List (DensePoly R)) : List R :=
  collinsProjectionWith SubresultantMinor.det F

end DensePoly
end Hex
