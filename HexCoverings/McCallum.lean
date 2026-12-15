/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/

module

public import HexCoverings.Resultant
public import HexCoverings.Refute

@[expose] public section

/-!
McCallum's and Lazard's projections of a family, as checked by McCallum and Lazard certificates
(`Hex.CAD.Cert`): `mcProjection` and `lzProjection`, the primitivity check `primIn`, and the
subresultant-chain certificates of their resultants (`ResCerts`, `resCerts`).
-/

namespace Hex.CAD.Cert

open Hex Hex.RealFormula Hex.Coverings.Cert

abbrev KPoly := Hex.Coverings.KPoly

/-- Subresultant-chain certificates (`Hex.Coverings.Chain.Cert`) for the resultants of a McCallum
or Lazard projection: `args[i]` for the `i`-th resultant argument (`mcArgs`), and `prim[m][j][i]`
for the `i`-th pair (`pairs`) of member `m`'s coefficients read in `x_j` (`primIn`). A resultant
with a linear input is a substitution and needs none; a missing or rejected certificate leaves
any other to the Laplace determinant (`Hex.Coverings.Chain.resultant`), so the certificates never
change what is checked. -/
structure ResCerts where
  args : List (Option Hex.Coverings.Chain.Witness) := []
  prim : List (List (List (Option Hex.Coverings.Chain.Witness))) := []
  deriving Inhabited

/-- Largest determinant replayed by the checker. A level's projection is computed with the
Laplace determinant of Sylvester matrices of size at most twice the family's degree in the main
variable, so a family above this bound is refused before any determinant is expanded. The
default `Budget.detSize` of the exporter is the same bound. -/
def replayDetSize : Nat := 8

/-- Degree of a kernel polynomial in coordinate `k`. -/
def degIn (k : Nat) (f : KPoly) : Nat := f.foldl (fun d t => max d (t.1.getD k 0)) 0

/-- Dense views of a family in `k + 1` variables, with the main variable moved to coordinate
`0`, as in `projection`. -/
def views (k : Nat) (family : List KPoly) : List (DensePoly (Poly k)) :=
  family.map fun f =>
    MvPoly.toUnivariate 0 Mono.lex
      (MvPoly.rename Mono.lex (Hex.Coverings.Cert.toFront k)
        (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))

/-- The dense view of one member (`views`). -/
def viewK (k : Nat) (f : KPoly) : DensePoly (Poly k) :=
  MvPoly.toUnivariate 0 Mono.lex
    (MvPoly.rename Mono.lex (Hex.Coverings.Cert.toFront k)
      (MvPoly.Kernel.denote f : RealFormula.Poly (k + 1)))

/-- Swap coordinates `i` and `j` of a kernel list. -/
def swapK (i j : Nat) (f : KPoly) : KPoly :=
  f.map fun (e, c) => ((e.set i (e.getD j 0)).set j (e.getD i 0), c)

/-- The pairs `(vs[i], vs[j])` with `i < j`, in list order. -/
def pairs {α : Type} (vs : List α) : List (α × α) :=
  vs.zipIdx.flatMap fun (v, i) => (vs.drop (i + 1)).map (v, ·)

/-- The coefficients `cs` of a member, kernel lists in `k` variables, read in `x_j`: moved last,
then viewed as in `views`. -/
def viewsIn (k j : Nat) (cs : List KPoly) : List (DensePoly (Poly (k - 1))) :=
  views (k - 1) (cs.map (swapK j (k - 1)))

/-- Some pair of `ps` has a nonzero resultant, the `i`-th computed with the chain certificate
`cs[i]` when there is one (`Hex.Coverings.Chain.resultant`). -/
def anyNonzero {k : Nat} :
    List (DensePoly (Poly k) × DensePoly (Poly k)) → List (Option Hex.Coverings.Chain.Witness) → Bool
  | [], _ => false
  | (v, w) :: rest, cs =>
    !(Hex.Coverings.Chain.resultant cs.head?.join v w).isEmpty || anyNonzero rest cs.tail

/-- Primitivity in coordinate `x_j` of a member whose nonzero coefficients in its main variable
are `cs`, kernel lists in `k` variables: read in `x_j` (`viewsIn`), some coefficient has degree
zero, or two have a nonzero resultant, computed with the chain certificates `ps`, one per pair
(`anyNonzero`). Either way no common divisor of the coefficients has positive degree in `x_j`.
Coefficients above the replay bound in `x_j` are refused before any dense view is built. -/
def primIn (k j : Nat) (cs : List KPoly) (ps : List (Option Hex.Coverings.Chain.Witness) := []) :
    Bool :=
  (cs.all fun q => 2 * degIn j q ≤ replayDetSize) &&
  (let vs := viewsIn k j cs
   vs.any (·.natDegree == 0) || anyNonzero (pairs vs) ps)

/-- The resultant arguments of McCallum's projection of the views `vs`: `(f, f′)` for each
member of degree at least two, and each pair `(f, g)` in list order. -/
def mcArgs {k : Nat} (vs : List (DensePoly (Poly k))) :
    List (DensePoly (Poly k) × DensePoly (Poly k)) :=
  vs.filterMap (fun v => if 2 ≤ v.natDegree then some (v, v.derivative) else none) ++ pairs vs

/-- The resultants of the arguments `args`, the `i`-th computed with the chain certificate
`cs[i]` when there is one (`Hex.Coverings.Chain.resultant`), or `none` at the first that
vanishes. -/
def nonzeroRes {k : Nat} :
    List (DensePoly (Poly k) × DensePoly (Poly k)) → List (Option Hex.Coverings.Chain.Witness) →
      Option (List KPoly)
  | [], _ => some []
  | (f, g) :: rest, cs =>
    let r := Hex.Coverings.Chain.resultant cs.head?.join f g
    if r.isEmpty then none else (nonzeroRes rest cs.tail).map (r :: ·)

/-- McCallum's projection of a family in `k + 1` variables, as kernel lists in `k` variables, or
`none` unless the family is a basis that a McCallum certificate accepts. Every member must have
positive degree in the main variable and be primitive, certified one base variable at a time
(`primIn`); every resultant `Res(f, f′)` of a member of degree at least two, and `Res(f, g)` of
every pair of members, must be nonzero. The members are the nonzero coefficients of each member
and these resultants, each computed once. The checks apply at every level, including over `ℝ⁰`
(`k = 0`), where the members are integer constants. The resultants are computed with the chain
certificates `rc` where there are any (`ResCerts`). -/
def mcProjection (k : Nat) (family : List KPoly) (rc : ResCerts := {}) :
    Option (List KPoly) :=
  let vs := views k family
  let cs := vs.map fun v =>
    (List.range (v.natDegree + 1)).map fun j => MvPoly.Kernel.toList (v.coeff j)
  if !((vs.zip cs).zipIdx.all fun ((v, c), m) => 0 < v.natDegree &&
      (List.range k).all fun j =>
        primIn k j (c.filter (!·.isEmpty)) ((rc.prim.getD m []).getD j [])) then none else
  (nonzeroRes (mcArgs vs) rc.args).map fun rs =>
    ((cs.flatten.filter (!·.isEmpty)) ++ rs).eraseDups

/-- Lazard's projection of a family in `k + 1` variables, as kernel lists in `k` variables, or
`none` unless the family is a basis that a Lazard certificate accepts. Every member must have
positive degree in the main variable and be primitive, certified one base variable at a time
(`primIn`); every resultant `Res(f, f′)` of a member of degree at least two, and `Res(f, g)` of
every pair of members, must be nonzero. The members are the leading and trailing (lowest
nonzero) coefficients of each member and these resultants. The resultants are computed as in
`mcProjection`. -/
def lzProjection (k : Nat) (family : List KPoly) (rc : ResCerts := {}) :
    Option (List KPoly) :=
  let vs := views k family
  let cs := vs.map fun v => ((List.range (v.natDegree + 1)).map fun j =>
    MvPoly.Kernel.toList (v.coeff j)).filter (!·.isEmpty)
  if !((vs.zip cs).zipIdx.all fun ((v, c), m) => 0 < v.natDegree &&
      (List.range k).all fun j => primIn k j c ((rc.prim.getD m []).getD j [])) then
    none else
  (nonzeroRes (mcArgs vs) rc.args).map fun rs =>
    ((cs.flatMap fun c => c.head?.toList ++ c.getLast?.toList) ++ rs).eraseDups

/-- Chain certificates for the pairs that `primIn k j cs` reads: none when a coefficient is above
the replay bound or has degree zero in `x_j`, and otherwise one per pair up to the first with a
nonzero resultant. -/
def primCerts (k j : Nat) (cs : List KPoly) : List (Option Hex.Coverings.Chain.Witness) :=
  if !(cs.all fun q => 2 * degIn j q ≤ replayDetSize) then [] else
  let vs := viewsIn k j cs
  if vs.any (·.natDegree == 0) then [] else
  let rec go : List (DensePoly (Poly (k - 1)) × DensePoly (Poly (k - 1))) →
      List (Option Hex.Coverings.Chain.Witness)
    | [] => []
    | (v, w) :: rest =>
      let (c, r) := Hex.Coverings.Chain.certify v w
      if r.isEmpty then c :: go rest else [c]
  go (pairs vs)

/-- Chain certificates for the resultants of McCallum's or Lazard's projection of a family in
`k + 1` variables (`ResCerts`), each checked by `check` before it is kept
(`Hex.Coverings.Chain.certify`). The projection then checks each once more as it computes the
resultants. -/
def resCerts (k : Nat) (family : List KPoly) : ResCerts :=
  let vs := views k family
  { args := (mcArgs vs).map fun (f, g) => (Hex.Coverings.Chain.certify f g).1
    prim := vs.map fun v =>
      let c := ((List.range (v.natDegree + 1)).map fun j =>
        MvPoly.Kernel.toList (v.coeff j)).filter (!·.isEmpty)
      (List.range k).map fun j => primCerts k j c }

end Hex.CAD.Cert
