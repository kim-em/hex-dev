/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import HexRCF.RealCoefficients.PolynomialBuild
public section

/-! Atoms of the form `a * x + b` with rational `a ≠ 0` and `b` have one exact
rational root. They are decided by their root's position among sorted rational
points; the remaining atoms keep the polynomial-cell certificate of
`PolynomialBuild`, whose root intervals avoid every rational point. A real
point then lies in one cell of each decomposition, and the pairs of cells that
meet cover the line. -/

namespace Hex.RCF.RealCoefficients.LinearAtoms
open Hex Hex.OrderedFn.Oracle PolynomialBounds
open Hex.RealFormula (QF Quantifier)

/-- An atom whose compiled query is `constant + slope * X`, with its root at
`points[index]`. -/
structure Linear (n : Nat) where
  atom : RealFormula.Poly (n + 1)
  constant : Rat
  slope : Rat
  index : Nat

/-- Linear atoms, their sorted rational roots, and the cell certificate of the
remaining atoms. -/
structure Certificate (n : Nat) where
  linear : Array (Linear n)
  points : Array Rat
  base : PolynomialBuild.Certificate n

/-- The first linear entry for an atom. Filtering and sign lookup share it. -/
@[expose] def find (linear : Array (Linear n)) (atom : RealFormula.Poly (n + 1)) :
    Option (Linear n) :=
  linear.toList.find? (fun l => l.atom == atom)

/-- A conjunction whose atoms are exactly the given polynomials. -/
@[expose] def ofPolys : List (RealFormula.Poly m) → QF m
  | [] => .tt
  | p :: ps => .and (.atom ⟨p, .eq⟩) (ofPolys ps)

/-- The atoms without a linear entry, as a formula for the cell certificate. -/
@[expose] def symbolic (linear : Array (Linear n)) (formula : QF (n + 1)) : QF (n + 1) :=
  ofPolys (formula.polys.filter fun p => (find linear p).isNone)

/-- The compiled query is exactly `constant + slope * X` with root `points[index]`. -/
@[expose] def Linear.check (points : Array Rat) (l : Linear n) : Bool :=
  let q := PolynomialBuild.query l.atom
  q.size == 2 && q.coeff 0 == MvPoly.C l.constant && q.coeff 1 == MvPoly.C l.slope &&
    l.slope != 0 &&
    match points[l.index]? with
    | some p => l.constant + l.slope * p == 0
    | none => false

/-- Every root interval lies weakly on one side of every rational point. Its
root is strictly inside, so equality with an endpoint is allowed. Folds run
over lists, which the kernel reduces structurally. -/
@[expose] def separated (intervals : Array DyadicInterval) (points : Array Rat) : Bool :=
  intervals.toList.all fun I =>
    points.toList.all fun q => decide (I.upper.toRat ≤ q) || decide (q ≤ I.lower.toRat)

@[expose] def check (bounds : Fin n → Bounds) (formula : QF (n + 1)) (cert : Certificate n) : Bool :=
  PolynomialBuild.check bounds (symbolic cert.linear formula) cert.base &&
    cert.linear.toList.all (Linear.check cert.points) &&
    decide (cert.points.toList.Pairwise (· < ·)) &&
    separated cert.base.isolation.isolations.intervals cert.points

/-- Whether the `i`-th root interval lies below the `j`-th point. Under
`separated` this decides `root i < points[j]`. -/
@[expose] def below (intervals : Array DyadicInterval) (points : Array Rat) (i j : Nat) : Bool :=
  match intervals[i]?, points[j]? with
  | some I, some q => decide (I.upper.toRat ≤ q)
  | _, _ => false

/-- Whether a root cell and a rational cell meet. Absent bounds are infinite. -/
@[expose] def meets (intervals : Array DyadicInterval) (points : Array Rat) :
    Cell intervals.size → Cell points.size → Bool
  | .root _, .root _ => false
  | .root i, .open c =>
      (c.val == 0 || !below intervals points i.val (c.val - 1)) &&
        (c.val == points.size || below intervals points i.val c.val)
  | .open a, .root j =>
      (a.val == 0 || below intervals points (a.val - 1) j.val) &&
        (a.val == intervals.size || !below intervals points a.val j.val)
  | .open a, .open c =>
      (a.val == 0 || c.val == points.size || below intervals points (a.val - 1) c.val) &&
        (c.val == 0 || a.val == intervals.size || !below intervals points a.val (c.val - 1))

/-- The sign of `slope * (x - points[index])` on a rational cell. -/
@[expose] def Linear.sign (l : Linear n) : Cell r → Sign
  | .root j =>
      if j.val = l.index then .zero
      else if Decidable.decide (l.index < j.val) == Decidable.decide (0 < l.slope) then .pos else .neg
  | .open c => if Decidable.decide (l.index < c.val) == Decidable.decide (0 < l.slope) then .pos else .neg

/-- Cell signs: exact linear signs, otherwise the polynomial-cell signs. -/
@[expose] def signOf (cert : Certificate n)
    (pair : Cell cert.base.isolation.isolations.intervals.size × Cell cert.points.size)
    (atom : RealFormula.Poly (n + 1)) : Option Sign :=
  match find cert.linear atom with
  | some l => some (l.sign pair.2)
  | none => Decision.cellSign
      (QueryReplay.cached (PolynomialSigns.lookup cert.base.entries cert.base.index))
      PolynomialBuild.point PolynomialBuild.query cert.base.isolation
      (cert.base.rows.value cert.base.isolation.total) pair.1 atom

/-- Every pair of cells, in order. Pairs that do not meet are filtered. -/
@[expose] def pairs (k r : Nat) : Array (Cell k × Cell r) :=
  ((Cell.all k).toList.flatMap fun a => (Cell.all r).toList.map fun b => (a, b)).toArray

/-- Strictly evaluate every meeting pair of cells. -/
@[expose] def run (formula : QF (n + 1)) (quantifier : Quantifier) (cert : Certificate n) :
    Option Bool :=
  let intervals := cert.base.isolation.isolations.intervals
  let relevant := fun pair : Cell intervals.size × Cell cert.points.size =>
    meets intervals cert.points pair.1 pair.2
  let row := fun pair => formula.evalSigns (signOf cert pair)
  match quantifier with
  | .forallReal => OptionFold.allWhereArray (pairs intervals.size cert.points.size) relevant row
  | .existsReal => OptionFold.anyWhereArray (pairs intervals.size cert.points.size) relevant row

/-! Proposal construction. -/

/-- The rational value of a constant coefficient. -/
def constant? (p : Poly n) : Option Rat :=
  let c := MvPoly.coeff Mono.zero p
  if MvPoly.C c == p then some c else none

/-- The constant and slope of an atom whose compiled query has degree one. -/
def affine? (atom : RealFormula.Poly (n + 1)) : Option (Rat × Rat) := do
  let q := PolynomialBuild.query atom
  if q.size != 2 then none
  let constant ← constant? (q.coeff 0)
  let slope ← constant? (q.coeff 1)
  if slope == 0 then none
  some (constant, slope)

private def insertSorted (q : Rat) : List Rat → List Rat
  | [] => [q]
  | p :: ps => if q < p then q :: p :: ps else if q == p then p :: ps else p :: insertSorted q ps

/-- Linear atoms of a formula and their sorted rational roots. -/
def classify (formula : QF (n + 1)) : Array (Linear n) × Array Rat := Id.run do
  let mut found : List (RealFormula.Poly (n + 1) × Rat × Rat) := []
  let mut roots : List Rat := []
  for atom in formula.polys do
    if found.any (·.1 == atom) then continue
    if let some (constant, slope) := affine? atom then
      found := found ++ [(atom, constant, slope)]
      roots := insertSorted (-constant / slope) roots
  let points := roots.toArray
  let linear := found.toArray.map fun (atom, constant, slope) =>
    { atom, constant, slope, index := (points.findIdx? (· == -constant / slope)).getD 0 }
  return (linear, points)

private def count? (sign : E → Int) (point : Dyadic → E) [Zero E] [DecidableEq E] [One E]
    [Add E] [Sub E] [Mul E] [NatCast E]
    (head : DensePoly E) (total : TarskiCertificate E E Unit) (lower upper : Dyadic) : Option Int :=
  if !(decide (lower < upper)) || sign (head.eval (point lower)) == 0 ||
      sign (head.eval (point upper)) == 0 then
    none
  else
    some <| (TarskiCertificate.fromChains sign (EndpointSigns.ofSign sign) ()
      head 1 (.finite (point lower)) (.finite (point upper))
      total.squarefree total.remainders).value

/-- Bisect one root interval until no rational point is strictly inside. A
midpoint with an unresolved or zero sign moves toward the lower endpoint. -/
private def refine (sign : Poly n → Int) (head : DensePoly (Poly n))
    (total : TarskiCertificate (Poly n) (Poly n) Unit) (points : Array Rat) :
    Nat → DyadicInterval → Option DyadicInterval
  | 0, _ => none
  | fuel + 1, I =>
      if points.all (fun q => decide (I.upper.toRat ≤ q) || decide (q ≤ I.lower.toRat)) then
        some I
      else
        let rec pivot : Nat → Dyadic → Option Dyadic
          | 0, _ => none
          | tries + 1, upper =>
              let mid := (I.lower + upper) >>> (1 : Int)
              if sign (head.eval (PolynomialBuild.point mid)) != 0 then some mid
              else pivot tries mid
        match pivot 8 I.upper with
        | none => none
        | some mid =>
            if hl : I.lower < mid then
              if hu : mid < I.upper then
                match count? sign PolynomialBuild.point head total I.lower mid with
                | some 1 => refine sign head total points fuel ⟨I.lower, mid, hl⟩
                | some 0 =>
                    if count? sign PolynomialBuild.point head total mid I.upper == some 1 then
                      refine sign head total points fuel ⟨mid, I.upper, hu⟩
                    else none
                | _ => none
              else none
            else none

/-- Root intervals that avoid every rational point. A carrier that vanishes
formally at a rational point has a root there that no interval can avoid. -/
def separate (points : Array Rat) (sign : Poly n → Int) (head : DensePoly (Poly n))
    (total : TarskiCertificate (Poly n) (Poly n) Unit) (proposed : IsolationCert) :
    Option IsolationCert := do
  if points.any (fun q => head.eval (MvPoly.C q) == 0) then none
  let intervals ← proposed.intervals.mapM (refine sign head total points 128)
  some ⟨intervals⟩

/-- A split certificate when the formula has both linear and other atoms and
every check passes; otherwise the caller uses the whole-product route. -/
def build (bounds : Fin n → Bounds) (formula : QF (n + 1)) (depth : Nat) :
    Option (Certificate n) := do
  let (linear, points) := classify formula
  if linear.isEmpty then none
  let rest := symbolic linear formula
  if rest.polys.isEmpty then none
  let base ← (PolynomialBuild.buildResult bounds rest depth (separate points)).toOption
  let cert : Certificate n := ⟨linear, points, base⟩
  if check bounds formula cert then some cert else none

end Hex.RCF.RealCoefficients.LinearAtoms
